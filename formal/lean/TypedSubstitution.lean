import ContextWeakening

/-!
Typed substitution and weak-head subject reduction for the numeric-sort
reference.

`Converts` asks for a shared result of the specific big-step normalizer. A
substitution instance of a convertible pair need not normalize, so typed
substitution cannot transport conversion premises without a normalization
argument. This file therefore separates three layers.

1. Parallel beta/zeta/delta reduction, its complete developments and its
   confluence, proved unconditionally for environments whose delta values are
   closed. `Joinable` is joinability under its reflexive-transitive closure.
   Every `Converts` pair is joinable, and joinable terms with normal forms
   convert.
2. An explicit premise, `TypeNormalization`, that inferred types and sorted
   terms in valid contexts have normal forms. It is the open normalization
   obligation of the roadmap. It is assumed here, never proved.
3. Typed substitution and subject reduction from those two layers. Typed
   substitution concludes an actual inferred type joinable with the substituted
   original type, and keeps every `HasSort` level exactly. Subject reduction for
   weak-head beta/zeta/delta steps, and therefore for `HeadReduces`, concludes
   `Converts` between the new and the original inferred type.

No termination, strong normalization, native refinement, eta, proof
irrelevance or full Lean-kernel compatibility is asserted.
-/
namespace GooseTypedSubstitution
open GooseExpressionDag GooseSubstitution GooseTypingConversion
open GooseSemanticEnvironment GooseEnvironmentScope GooseContextWeakening

/-! ## Index arithmetic for lifting and substitution -/

/- Core's `Nat.add_sub_cancel` and `Nat.exists_eq_add_of_lt` depend on
`propext`; these constructive versions keep the closures empty. -/
private theorem add_sub_cancel_exact (n : Nat) : ∀ m, n + m - m = n
  | 0 => rfl
  | m + 1 => (Nat.succ_sub_succ (n + m) m).trans (add_sub_cancel_exact n m)

private theorem exists_eq_add_of_lt_exact {m : Nat} : ∀ {n : Nat}, m < n → ∃ k, n = m + k + 1
  | 0, less => False.elim (Nat.not_lt_zero _ less)
  | n + 1, less => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ less) with smaller | same
    · obtain ⟨k, shape⟩ := exists_eq_add_of_lt_exact smaller
      exact ⟨k + 1, congrArg Nat.succ shape⟩
    · exact ⟨0, congrArg Nat.succ same.symm⟩

private theorem app_eq {fn fn' arg arg' : Expr} (fnEq : fn = fn') (argEq : arg = arg') :
    Expr.app fn arg = Expr.app fn' arg' := by rw [fnEq, argEq]

private theorem lam_eq {domain domain' body body' : Expr} (domainEq : domain = domain') (bodyEq : body = body') :
    Expr.lam domain body = Expr.lam domain' body' := by rw [domainEq, bodyEq]

private theorem pi_eq {domain domain' body body' : Expr} (domainEq : domain = domain') (bodyEq : body = body') :
    Expr.pi domain body = Expr.pi domain' body' := by rw [domainEq, bodyEq]

private theorem letE_eq {type type' value value' body body' : Expr} (typeEq : type = type')
    (valueEq : value = value') (bodyEq : body = body') :
    Expr.letE type value body = Expr.letE type' value' body' := by rw [typeEq, valueEq, bodyEq]

/-- A lift whose cutoff lies inside a block of fresh slots merges with it. -/
theorem lift_lift_inside (expression : Expr) (amount first gap base : Nat) (order : gap ≤ first) :
    lift amount (gap + base) (lift first base expression) = lift (first + amount) base expression := by
  induction expression generalizing base with
  | sort | const => rfl
  | var index =>
    by_cases below : index < base
    · rw [lift_var_below first base index below,
          lift_var_below amount _ _ (Nat.lt_of_lt_of_le below (Nat.le_add_left base gap)),
          lift_var_below _ base index below]
    · have above := Nat.le_of_not_gt below
      have bound : gap + base ≤ index + first := by
        rw [Nat.add_comm index first]
        exact Nat.add_le_add order above
      rw [lift_var_at_or_above first base index above, lift_var_at_or_above amount _ _ bound,
          lift_var_at_or_above _ base index above]
      exact congrArg Expr.var (Nat.add_assoc index first amount)
  | app fn arg ihFn ihArg => exact app_eq (ihFn base) (ihArg base)
  | lam domain body ihDomain ihBody => exact lam_eq (ihDomain base) (ihBody (base + 1))
  | pi domain body ihDomain ihBody => exact pi_eq (ihDomain base) (ihBody (base + 1))
  | letE type value body ihType ihValue ihBody =>
    exact letE_eq (ihType base) (ihValue base) (ihBody (base + 1))

/-- Substituting past a block of fresh slots commutes with that block. -/
theorem substitute_lift_inside (replacement expression : Expr) (cutoff width base : Nat) :
    substitute replacement (cutoff + width + base) (lift width base expression) =
      lift width base (substitute replacement (cutoff + base) expression) := by
  induction expression generalizing base with
  | sort | const => rfl
  | var index =>
    by_cases below : index < base
    · have outerBound : index < cutoff + width + base :=
        Nat.lt_of_lt_of_le below (Nat.le_add_left base (cutoff + width))
      have innerBound : index < cutoff + base := Nat.lt_of_lt_of_le below (Nat.le_add_left base cutoff)
      rw [lift_var_below width base index below, substitute_var_below _ _ _ outerBound,
          substitute_var_below _ _ _ innerBound, lift_var_below width base index below]
    · have above := Nat.le_of_not_gt below
      rw [lift_var_at_or_above width base index above]
      by_cases older : index < cutoff + base
      · have shifted : index + width < cutoff + width + base := by
          rw [Nat.add_right_comm cutoff width base]
          exact Nat.add_lt_add_right older width
        rw [substitute_var_below _ _ _ shifted, substitute_var_below _ _ _ older,
            lift_var_at_or_above width base index above]
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt older) with newer | equal
        · cases index with
          | zero => exact False.elim (Nat.not_lt_zero _ newer)
          | succ index =>
            have shifted : cutoff + width + base < index + 1 + width := by
              rw [Nat.add_right_comm cutoff width base]
              exact Nat.add_lt_add_right newer width
            have tail : base ≤ index := Nat.le_trans (Nat.le_add_left base cutoff) (Nat.le_of_lt_succ newer)
            rw [substitute_var_above _ _ _ shifted, substitute_var_above _ _ _ newer,
                add_sub_cancel_exact _ 1, lift_var_at_or_above width base index tail,
                Nat.add_right_comm index 1 width, add_sub_cancel_exact _ 1]
        · subst equal
          have merged := lift_lift_inside replacement width (cutoff + base) base 0 (Nat.le_add_left base cutoff)
          rw [Nat.add_zero] at merged
          rw [Nat.add_right_comm cutoff base width, substitute_var_equal, substitute_var_equal, merged,
              Nat.add_right_comm cutoff base width]
  | app fn arg ihFn ihArg => exact app_eq (ihFn base) (ihArg base)
  | lam domain body ihDomain ihBody => exact lam_eq (ihDomain base) (ihBody (base + 1))
  | pi domain body ihDomain ihBody => exact pi_eq (ihDomain base) (ihBody (base + 1))
  | letE type value body ihType ihValue ihBody =>
    exact letE_eq (ihType base) (ihValue base) (ihBody (base + 1))

/-- A replacement lifted past the substituted slot loses exactly that slot. -/
theorem substitute_lift_past (replacement expression : Expr) (cutoff amount base : Nat)
    (order : cutoff ≤ amount) :
    substitute replacement (cutoff + base) (lift (amount + 1) base expression) = lift amount base expression := by
  induction expression generalizing base with
  | sort | const => rfl
  | var index =>
    by_cases below : index < base
    · rw [lift_var_below _ base index below,
          substitute_var_below _ _ _ (Nat.lt_of_lt_of_le below (Nat.le_add_left base cutoff)),
          lift_var_below _ base index below]
    · have above := Nat.le_of_not_gt below
      have bound : cutoff + base < index + amount + 1 := by
        rw [Nat.add_comm index amount]
        exact Nat.lt_succ_of_le (Nat.add_le_add order above)
      rw [lift_var_at_or_above _ base index above, lift_var_at_or_above _ base index above]
      change substitute replacement (cutoff + base) (.var (index + amount + 1)) = _
      rw [substitute_var_above _ _ _ bound, add_sub_cancel_exact _ 1]
  | app fn arg ihFn ihArg => exact app_eq (ihFn base) (ihArg base)
  | lam domain body ihDomain ihBody => exact lam_eq (ihDomain base) (ihBody (base + 1))
  | pi domain body ihDomain ihBody => exact pi_eq (ihDomain base) (ihBody (base + 1))
  | letE type value body ihType ihValue ihBody =>
    exact letE_eq (ihType base) (ihValue base) (ihBody (base + 1))

/-- Two substitutions commute when the outer slot lies above the inner one. -/
theorem substitute_substitute (replacement value expression : Expr) (cutoff depth : Nat) :
    substitute replacement (cutoff + depth) (substitute value depth expression) =
      substitute (substitute replacement cutoff value) depth
        (substitute replacement (cutoff + depth + 1) expression) := by
  induction expression generalizing depth with
  | sort | const => rfl
  | var index =>
    by_cases below : index < depth
    · have deeper : index < cutoff + depth + 1 :=
        Nat.lt_of_lt_of_le below (Nat.le_trans (Nat.le_add_left depth cutoff) (Nat.le_succ _))
      rw [substitute_var_below _ _ _ below,
          substitute_var_below _ _ _ (Nat.lt_of_lt_of_le below (Nat.le_add_left depth cutoff)),
          substitute_var_below _ _ _ deeper, substitute_var_below _ _ _ below]
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt below) with above | equal
      · cases index with
        | zero => exact False.elim (Nat.not_lt_zero _ above)
        | succ index =>
          rw [substitute_var_above _ _ _ above, add_sub_cancel_exact _ 1]
          have inner : depth ≤ index := Nat.le_of_lt_succ above
          by_cases outer : index < cutoff + depth
          · rw [substitute_var_below _ _ _ outer, substitute_var_below _ _ _ (Nat.succ_lt_succ outer),
                substitute_var_above _ _ _ above, add_sub_cancel_exact _ 1]
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt outer) with beyond | same
            · cases index with
              | zero => exact False.elim (Nat.not_lt_zero _ beyond)
              | succ index =>
                rw [substitute_var_above _ _ _ beyond, add_sub_cancel_exact _ 1,
                    substitute_var_above _ _ _ (Nat.succ_lt_succ beyond), Nat.succ_sub_one,
                    substitute_var_above _ _ _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left depth cutoff)
                      (Nat.le_of_lt_succ beyond)) (Nat.lt_succ_self _)),
                    Nat.succ_sub_one]
            · subst same
              have past := substitute_lift_past (substitute replacement cutoff value) replacement depth
                (cutoff + depth) 0 (Nat.le_add_left depth cutoff)
              rw [Nat.add_zero] at past
              rw [substitute_var_equal, substitute_var_equal, past]
      · rw [← equal]
        have inside := substitute_lift_inside replacement value cutoff depth 0
        rw [Nat.add_zero, Nat.add_zero] at inside
        rw [substitute_var_equal, inside,
            substitute_var_below _ _ _ (Nat.lt_succ_of_le (Nat.le_add_left depth cutoff)),
            substitute_var_equal]
  | app fn arg ihFn ihArg => exact app_eq (ihFn depth) (ihArg depth)
  | lam domain body ihDomain ihBody => exact lam_eq (ihDomain depth) (ihBody (depth + 1))
  | pi domain body ihDomain ihBody => exact pi_eq (ihDomain depth) (ihBody (depth + 1))
  | letE type value body ihType ihValue ihBody =>
    exact letE_eq (ihType depth) (ihValue depth) (ihBody (depth + 1))

theorem substitute_substitute_top (replacement value expression : Expr) (cutoff : Nat) :
    substitute replacement cutoff (substitute value 0 expression) =
      substitute (substitute replacement cutoff value) 0 (substitute replacement (cutoff + 1) expression) :=
  substitute_substitute replacement value expression cutoff 0

private theorem lift_substitute_top (expression replacement : Expr) (cutoff : Nat) :
    lift 1 cutoff (substitute replacement 0 expression) =
      substitute (lift 1 cutoff replacement) 0 (lift 1 (cutoff + 1) expression) :=
  lift_after_substitute expression replacement cutoff 0

/-! ## Parallel reduction and confluence -/

/-- Parallel beta/zeta/delta reduction. Delta unfolds to the raw stored value. -/
inductive Par (environment : Environment) : Expr → Expr → Prop where
  | sort (level) : Par environment (.sort level) (.sort level)
  | var (index) : Par environment (.var index) (.var index)
  | const (name) : Par environment (.const name) (.const name)
  | delta {name binding} : find environment name = some binding →
      Par environment (.const name) binding.value
  | app {fn fn' arg arg'} : Par environment fn fn' → Par environment arg arg' →
      Par environment (.app fn arg) (.app fn' arg')
  | lam {domain domain' body body'} : Par environment domain domain' → Par environment body body' →
      Par environment (.lam domain body) (.lam domain' body')
  | pi {domain domain' body body'} : Par environment domain domain' → Par environment body body' →
      Par environment (.pi domain body) (.pi domain' body')
  | letE {type type' value value' body body'} : Par environment type type' →
      Par environment value value' → Par environment body body' →
      Par environment (.letE type value body) (.letE type' value' body')
  | beta {domain body body' arg arg'} : Par environment body body' → Par environment arg arg' →
      Par environment (.app (.lam domain body) arg) (substitute arg' 0 body')
  | zeta {type value value' body body'} : Par environment value value' → Par environment body body' →
      Par environment (.letE type value body) (substitute value' 0 body')

theorem par_refl (environment : Environment) (expression : Expr) : Par environment expression expression := by
  induction expression with
  | sort level => exact .sort level
  | var index => exact .var index
  | const name => exact .const name
  | app _ _ ihFn ihArg => exact .app ihFn ihArg
  | lam _ _ ihDomain ihBody => exact .lam ihDomain ihBody
  | pi _ _ ihDomain ihBody => exact .pi ihDomain ihBody
  | letE _ _ _ ihType ihValue ihBody => exact .letE ihType ihValue ihBody

theorem par_lift {environment : Environment} (values : LookupValuesClosed environment)
    {expression result : Expr} (step : Par environment expression result) (cutoff : Nat) :
    Par environment (lift 1 cutoff expression) (lift 1 cutoff result) := by
  induction step generalizing cutoff with
  | sort level => exact .sort level
  | var index => exact par_refl _ _
  | const name => exact .const name
  | @delta name binding found =>
    rw [lift_closed binding.value 1 cutoff (values _ _ found)]
    exact .delta found
  | app _ _ ihFn ihArg => exact .app (ihFn cutoff) (ihArg cutoff)
  | lam _ _ ihDomain ihBody => exact .lam (ihDomain cutoff) (ihBody (cutoff + 1))
  | pi _ _ ihDomain ihBody => exact .pi (ihDomain cutoff) (ihBody (cutoff + 1))
  | letE _ _ _ ihType ihValue ihBody => exact .letE (ihType cutoff) (ihValue cutoff) (ihBody (cutoff + 1))
  | beta _ _ ihBody ihArg =>
    rw [lift_substitute_top]
    exact .beta (ihBody (cutoff + 1)) (ihArg cutoff)
  | zeta _ _ ihValue ihBody =>
    rw [lift_substitute_top]
    exact .zeta (ihValue cutoff) (ihBody (cutoff + 1))

theorem par_lift_amount {environment : Environment} (values : LookupValuesClosed environment)
    {expression result : Expr} (step : Par environment expression result) (amount cutoff : Nat) :
    Par environment (lift amount cutoff expression) (lift amount cutoff result) := by
  induction amount with
  | zero => rw [lift_zero, lift_zero]; exact step
  | succ amount ih =>
    rw [← lift_add expression amount 1 cutoff, ← lift_add result amount 1 cutoff]
    exact par_lift values ih cutoff

theorem par_substitute {environment : Environment} (values : LookupValuesClosed environment)
    {replacement replacement' expression result : Expr} (inserted : Par environment replacement replacement')
    (step : Par environment expression result) (cutoff : Nat) :
    Par environment (substitute replacement cutoff expression) (substitute replacement' cutoff result) := by
  induction step generalizing cutoff with
  | sort level => exact .sort level
  | var index =>
    by_cases below : index < cutoff
    · rw [substitute_var_below _ _ _ below, substitute_var_below _ _ _ below]
      exact .var index
    · by_cases equal : index = cutoff
      · rw [equal, substitute_var_equal, substitute_var_equal]
        exact par_lift_amount values inserted cutoff 0
      · have above := Nat.lt_of_le_of_ne (Nat.le_of_not_gt below) (Ne.symm equal)
        rw [substitute_var_above _ _ _ above, substitute_var_above _ _ _ above]
        exact .var _
  | const name => exact .const name
  | @delta name binding found =>
    rw [substitute_closed binding.value replacement' cutoff (values _ _ found)]
    exact .delta found
  | app _ _ ihFn ihArg => exact .app (ihFn cutoff) (ihArg cutoff)
  | lam _ _ ihDomain ihBody => exact .lam (ihDomain cutoff) (ihBody (cutoff + 1))
  | pi _ _ ihDomain ihBody => exact .pi (ihDomain cutoff) (ihBody (cutoff + 1))
  | letE _ _ _ ihType ihValue ihBody => exact .letE (ihType cutoff) (ihValue cutoff) (ihBody (cutoff + 1))
  | beta _ _ ihBody ihArg =>
    rw [substitute_substitute_top]
    exact .beta (ihBody (cutoff + 1)) (ihArg cutoff)
  | zeta _ _ ihValue ihBody =>
    rw [substitute_substitute_top]
    exact .zeta (ihValue cutoff) (ihBody (cutoff + 1))

/-- Complete development: every redex present in the source is contracted. -/
inductive Develops (environment : Environment) : Expr → Expr → Prop where
  | sort (level) : Develops environment (.sort level) (.sort level)
  | var (index) : Develops environment (.var index) (.var index)
  | found {name binding} : find environment name = some binding →
      Develops environment (.const name) binding.value
  | missing {name} : find environment name = none → Develops environment (.const name) (.const name)
  | beta {domain body body' arg arg'} : Develops environment body body' → Develops environment arg arg' →
      Develops environment (.app (.lam domain body) arg) (substitute arg' 0 body')
  | app {fn fn' arg arg'} : notLambda fn = true → Develops environment fn fn' →
      Develops environment arg arg' → Develops environment (.app fn arg) (.app fn' arg')
  | lam {domain domain' body body'} : Develops environment domain domain' →
      Develops environment body body' → Develops environment (.lam domain body) (.lam domain' body')
  | pi {domain domain' body body'} : Develops environment domain domain' →
      Develops environment body body' → Develops environment (.pi domain body) (.pi domain' body')
  | zeta {type value value' body body'} : Develops environment value value' →
      Develops environment body body' → Develops environment (.letE type value body) (substitute value' 0 body')

theorem develops_exists (environment : Environment) (expression : Expr) :
    ∃ result, Develops environment expression result := by
  induction expression with
  | sort level => exact ⟨_, .sort level⟩
  | var index => exact ⟨_, .var index⟩
  | const name =>
    cases found : find environment name with
    | none => exact ⟨_, .missing found⟩
    | some binding => exact ⟨_, .found found⟩
  | app fn arg ihFn ihArg =>
    obtain ⟨arg', argDevelops⟩ := ihArg
    obtain ⟨fn', fnDevelops⟩ := ihFn
    cases fn with
    | lam domain body =>
      cases fnDevelops with
      | lam _ bodyDevelops => exact ⟨_, .beta bodyDevelops argDevelops⟩
    | sort | var | const | app | pi | letE => exact ⟨_, .app rfl fnDevelops argDevelops⟩
  | lam _ _ ihDomain ihBody =>
    obtain ⟨_, domainDevelops⟩ := ihDomain
    obtain ⟨_, bodyDevelops⟩ := ihBody
    exact ⟨_, .lam domainDevelops bodyDevelops⟩
  | pi _ _ ihDomain ihBody =>
    obtain ⟨_, domainDevelops⟩ := ihDomain
    obtain ⟨_, bodyDevelops⟩ := ihBody
    exact ⟨_, .pi domainDevelops bodyDevelops⟩
  | letE _ _ _ _ ihValue ihBody =>
    obtain ⟨_, valueDevelops⟩ := ihValue
    obtain ⟨_, bodyDevelops⟩ := ihBody
    exact ⟨_, .zeta valueDevelops bodyDevelops⟩

/-- Every parallel step reaches the complete development in one further step. -/
theorem par_to_development {environment : Environment} (values : LookupValuesClosed environment)
    {expression result : Expr} (step : Par environment expression result) :
    ∀ {development}, Develops environment expression development → Par environment result development := by
  induction step with
  | sort level => intro _ developed; cases developed; exact .sort level
  | var index => intro _ developed; cases developed; exact .var index
  | const name =>
    intro _ developed
    cases developed with
    | found found => exact .delta found
    | missing _ => exact .const name
  | delta found =>
    intro _ developed
    cases developed with
    | found other =>
      rw [found] at other
      cases other
      exact par_refl _ _
    | missing other =>
      rw [found] at other
      cases other
  | @app fn fn' arg arg' fnStep _ ihFn ihArg =>
    intro _ developed
    cases developed with
    | @beta domain body bodyDevelopment _ argDevelopment bodyDevelops argDevelops =>
      obtain ⟨_, domainDevelops⟩ := develops_exists environment domain
      have joined := ihFn (.lam domainDevelops bodyDevelops)
      cases fnStep with
      | lam _ _ =>
        cases joined with
        | lam _ bodyJoined => exact .beta bodyJoined (ihArg argDevelops)
    | app _ fnDevelops argDevelops => exact .app (ihFn fnDevelops) (ihArg argDevelops)
  | lam _ _ ihDomain ihBody =>
    intro _ developed
    cases developed with
    | lam domainDevelops bodyDevelops => exact .lam (ihDomain domainDevelops) (ihBody bodyDevelops)
  | pi _ _ ihDomain ihBody =>
    intro _ developed
    cases developed with
    | pi domainDevelops bodyDevelops => exact .pi (ihDomain domainDevelops) (ihBody bodyDevelops)
  | letE _ _ _ _ ihValue ihBody =>
    intro _ developed
    cases developed with
    | zeta valueDevelops bodyDevelops => exact .zeta (ihValue valueDevelops) (ihBody bodyDevelops)
  | beta _ _ ihBody ihArg =>
    intro _ developed
    cases developed with
    | beta bodyDevelops argDevelops =>
      exact par_substitute values (ihArg argDevelops) (ihBody bodyDevelops) 0
    | app neutral _ _ => cases neutral
  | zeta _ _ ihValue ihBody =>
    intro _ developed
    cases developed with
    | zeta valueDevelops bodyDevelops =>
      exact par_substitute values (ihValue valueDevelops) (ihBody bodyDevelops) 0

theorem par_diamond {environment : Environment} (values : LookupValuesClosed environment)
    {expression left right : Expr} (toLeft : Par environment expression left)
    (toRight : Par environment expression right) :
    ∃ joined, Par environment left joined ∧ Par environment right joined := by
  obtain ⟨development, developed⟩ := develops_exists environment expression
  exact ⟨development, par_to_development values toLeft developed, par_to_development values toRight developed⟩

/-- Reflexive-transitive closure of parallel reduction. -/
inductive ParStar (environment : Environment) : Expr → Expr → Prop where
  | refl (expression) : ParStar environment expression expression
  | step {first middle last} : Par environment first middle → ParStar environment middle last →
      ParStar environment first last

theorem par_star_trans {environment : Environment} {first middle last : Expr}
    (left : ParStar environment first middle) (right : ParStar environment middle last) :
    ParStar environment first last := by
  induction left with
  | refl => exact right
  | step step _ ih => exact .step step (ih right)

theorem par_star_single {environment : Environment} {first last : Expr}
    (step : Par environment first last) : ParStar environment first last := .step step (.refl last)

private theorem par_strip {environment : Environment} (values : LookupValuesClosed environment)
    {expression right : Expr} (many : ParStar environment expression right) :
    ∀ {left}, Par environment expression left →
      ∃ joined, ParStar environment left joined ∧ Par environment right joined := by
  induction many with
  | refl => intro left one; exact ⟨left, .refl left, one⟩
  | step first _ ih =>
    intro left one
    obtain ⟨middle, leftMiddle, firstMiddle⟩ := par_diamond values one first
    obtain ⟨joined, middleJoined, rightJoined⟩ := ih firstMiddle
    exact ⟨joined, .step leftMiddle middleJoined, rightJoined⟩

theorem par_star_confluent {environment : Environment} (values : LookupValuesClosed environment)
    {expression left right : Expr} (toLeft : ParStar environment expression left)
    (toRight : ParStar environment expression right) :
    ∃ joined, ParStar environment left joined ∧ ParStar environment right joined := by
  induction toLeft generalizing right with
  | refl => exact ⟨right, toRight, .refl right⟩
  | step first _ ih =>
    obtain ⟨middle, middleReached, rightMiddle⟩ := par_strip values toRight first
    obtain ⟨joined, leftJoined, middleJoined⟩ := ih middleReached
    exact ⟨joined, leftJoined, .step rightMiddle middleJoined⟩

theorem par_star_lift {environment : Environment} (values : LookupValuesClosed environment)
    {expression result : Expr} (many : ParStar environment expression result) (cutoff : Nat) :
    ParStar environment (lift 1 cutoff expression) (lift 1 cutoff result) := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (par_lift values first cutoff) ih

theorem par_star_substitute {environment : Environment} (values : LookupValuesClosed environment)
    {expression result : Expr} (many : ParStar environment expression result) (replacement : Expr)
    (cutoff : Nat) :
    ParStar environment (substitute replacement cutoff expression) (substitute replacement cutoff result) := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (par_substitute values (par_refl _ replacement) first cutoff) ih

private theorem par_star_app_left {environment : Environment} {fn fn' : Expr} (arg : Expr)
    (many : ParStar environment fn fn') : ParStar environment (.app fn arg) (.app fn' arg) := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (.app first (par_refl _ arg)) ih

private theorem par_star_app_right {environment : Environment} (fn : Expr) {arg arg' : Expr}
    (many : ParStar environment arg arg') : ParStar environment (.app fn arg) (.app fn arg') := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (.app (par_refl _ fn) first) ih

private theorem par_star_lam_left {environment : Environment} {domain domain' : Expr} (body : Expr)
    (many : ParStar environment domain domain') : ParStar environment (.lam domain body) (.lam domain' body) := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (.lam first (par_refl _ body)) ih

private theorem par_star_lam_right {environment : Environment} (domain : Expr) {body body' : Expr}
    (many : ParStar environment body body') : ParStar environment (.lam domain body) (.lam domain body') := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (.lam (par_refl _ domain) first) ih

private theorem par_star_pi_left {environment : Environment} {domain domain' : Expr} (body : Expr)
    (many : ParStar environment domain domain') : ParStar environment (.pi domain body) (.pi domain' body) := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (.pi first (par_refl _ body)) ih

private theorem par_star_pi_right {environment : Environment} (domain : Expr) {body body' : Expr}
    (many : ParStar environment body body') : ParStar environment (.pi domain body) (.pi domain body') := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (.pi (par_refl _ domain) first) ih

/-- Head reduction and normalization are particular parallel reduction sequences. -/
theorem head_reduction_par_star {environment : Environment} {expression result : Expr}
    (reduction : HeadReduces environment expression result) : ParStar environment expression result := by
  induction reduction with
  | sort | var | lam | pi => exact .refl _
  | delta found _ ih => exact .step (.delta found) ih
  | zeta _ ih => exact .step (.zeta (par_refl _ _) (par_refl _ _)) ih
  | @beta fn arg domain body _ _ _ ihFn ihBody =>
    exact par_star_trans (par_star_app_left arg ihFn) (.step (.beta (par_refl _ body) (par_refl _ arg)) ihBody)
  | app _ _ ih => exact par_star_app_left _ ih

theorem normalization_par_star {environment : Environment} {expression result : Expr}
    (reduction : Normalizes environment expression result) : ParStar environment expression result := by
  induction reduction with
  | sort first | var first => exact head_reduction_par_star first
  | @app _ a b a' b' first _ _ ihA ihB =>
    exact par_star_trans (head_reduction_par_star first)
      (par_star_trans (par_star_app_left b ihA) (par_star_app_right a' ihB))
  | @lam _ a b a' b' first _ _ ihA ihB =>
    exact par_star_trans (head_reduction_par_star first)
      (par_star_trans (par_star_lam_left b ihA) (par_star_lam_right a' ihB))
  | @pi _ a b a' b' first _ _ ihA ihB =>
    exact par_star_trans (head_reduction_par_star first)
      (par_star_trans (par_star_pi_left b ihA) (par_star_pi_right a' ihB))

/-- Normal forms of the big-step normalizer admit no parallel reduction. -/
theorem normal_form_par_fixed {environment : Environment} {normal result : Expr}
    (canonical : NormalForm normal) (step : Par environment normal result) : result = normal := by
  induction normal generalizing result with
  | sort | var => cases step; rfl
  | const | letE => cases canonical
  | app fn arg ihFn ihArg =>
    cases step with
    | app fnStep argStep => rw [ihFn canonical.1 fnStep, ihArg canonical.2.1 argStep]
    | beta _ _ =>
      have impossible := canonical.2.2
      cases impossible
  | lam domain body ihDomain ihBody =>
    cases step with
    | lam domainStep bodyStep => rw [ihDomain canonical.1 domainStep, ihBody canonical.2 bodyStep]
  | pi domain body ihDomain ihBody =>
    cases step with
    | pi domainStep bodyStep => rw [ihDomain canonical.1 domainStep, ihBody canonical.2 bodyStep]

theorem normal_form_par_star_fixed {environment : Environment} {normal result : Expr}
    (many : ParStar environment normal result) : NormalForm normal → result = normal := by
  induction many with
  | refl => intro _; rfl
  | step first _ ih =>
    intro canonical
    have same := normal_form_par_fixed canonical first
    subst same
    exact ih canonical

private theorem par_star_from_pi {environment : Environment} {start result : Expr}
    (many : ParStar environment start result) :
    ∀ {domain body}, start = .pi domain body →
      ∃ domain' body', result = .pi domain' body' ∧ ParStar environment domain domain' ∧
        ParStar environment body body' := by
  induction many with
  | refl => intro domain body same; exact ⟨domain, body, same, .refl _, .refl _⟩
  | step first _ ih =>
    intro domain body same
    subst same
    cases first with
    | pi domainStep bodyStep =>
      obtain ⟨domain', body', shape, domainMany, bodyMany⟩ := ih rfl
      exact ⟨domain', body', shape, .step domainStep domainMany, .step bodyStep bodyMany⟩

private theorem par_star_from_sort {environment : Environment} {start result : Expr}
    (many : ParStar environment start result) : ∀ {level}, start = .sort level → result = .sort level := by
  induction many with
  | refl => intro _ same; exact same
  | step first _ ih =>
    intro level same
    subst same
    cases first
    exact ih rfl

/-! ## Joinability -/

/-- Two expressions reach a common parallel reduct. -/
def Joinable (environment : Environment) (left right : Expr) : Prop :=
  ∃ joined, ParStar environment left joined ∧ ParStar environment right joined

theorem joinable_refl (environment : Environment) (expression : Expr) : Joinable environment expression expression :=
  ⟨expression, .refl _, .refl _⟩

theorem joinable_symm {environment : Environment} {left right : Expr}
    (joinable : Joinable environment left right) : Joinable environment right left := by
  obtain ⟨joined, leftMany, rightMany⟩ := joinable
  exact ⟨joined, rightMany, leftMany⟩

theorem joinable_trans {environment : Environment} (values : LookupValuesClosed environment)
    {left middle right : Expr} (first : Joinable environment left middle)
    (second : Joinable environment middle right) : Joinable environment left right := by
  obtain ⟨a, leftA, middleA⟩ := first
  obtain ⟨b, middleB, rightB⟩ := second
  obtain ⟨c, aC, bC⟩ := par_star_confluent values middleA middleB
  exact ⟨c, par_star_trans leftA aC, par_star_trans rightB bC⟩

theorem joinable_of_par_star {environment : Environment} {left right : Expr}
    (many : ParStar environment left right) : Joinable environment left right :=
  ⟨right, many, .refl right⟩

theorem joinable_of_converts {environment : Environment} {left right : Expr}
    (conversion : Converts environment left right) : Joinable environment left right := by
  obtain ⟨result, leftNormal, rightNormal⟩ := conversion
  exact ⟨result, normalization_par_star leftNormal, normalization_par_star rightNormal⟩

theorem joinable_substitute {environment : Environment} (values : LookupValuesClosed environment)
    {left right : Expr} (joinable : Joinable environment left right) (replacement : Expr) (cutoff : Nat) :
    Joinable environment (substitute replacement cutoff left) (substitute replacement cutoff right) := by
  obtain ⟨joined, leftMany, rightMany⟩ := joinable
  exact ⟨_, par_star_substitute values leftMany replacement cutoff,
    par_star_substitute values rightMany replacement cutoff⟩

theorem joinable_pi_body {environment : Environment} (domain : Expr) {body body' : Expr}
    (joinable : Joinable environment body body') :
    Joinable environment (.pi domain body) (.pi domain body') := by
  obtain ⟨joined, leftMany, rightMany⟩ := joinable
  exact ⟨_, par_star_pi_right domain leftMany, par_star_pi_right domain rightMany⟩

/-- Joinable expressions with normal forms have the same normal form. -/
theorem joinable_normal_forms_equal {environment : Environment} (values : LookupValuesClosed environment)
    {left right leftNormal rightNormal : Expr} (leftReduction : Normalizes environment left leftNormal)
    (rightReduction : Normalizes environment right rightNormal) (joinable : Joinable environment left right) :
    leftNormal = rightNormal := by
  obtain ⟨joined, leftJoined, rightJoined⟩ := joinable
  obtain ⟨a, leftNormalA, joinedA⟩ :=
    par_star_confluent values (normalization_par_star leftReduction) leftJoined
  obtain ⟨b, aB, rightNormalB⟩ :=
    par_star_confluent values (par_star_trans rightJoined joinedA) (normalization_par_star rightReduction)
  have leftFixed := normal_form_par_star_fixed leftNormalA (normalization_yields_normal_form leftReduction)
  subst leftFixed
  have leftFixedAgain := normal_form_par_star_fixed aB (normalization_yields_normal_form leftReduction)
  have rightFixed := normal_form_par_star_fixed rightNormalB (normalization_yields_normal_form rightReduction)
  exact leftFixedAgain.symm.trans rightFixed

theorem converts_of_joinable {environment : Environment} (values : LookupValuesClosed environment)
    {left right leftNormal rightNormal : Expr} (leftReduction : Normalizes environment left leftNormal)
    (rightReduction : Normalizes environment right rightNormal) (joinable : Joinable environment left right) :
    Converts environment left right := by
  have same := joinable_normal_forms_equal values leftReduction rightReduction joinable
  subst same
  exact ⟨_, leftReduction, rightReduction⟩

theorem converts_trans {environment : Environment} (values : LookupValuesClosed environment)
    {left middle right : Expr} (first : Converts environment left middle)
    (second : Converts environment middle right) : Converts environment left right := by
  have joinable := joinable_trans values (joinable_of_converts first) (joinable_of_converts second)
  obtain ⟨_, leftReduction, _⟩ := first
  obtain ⟨_, _, rightReduction⟩ := second
  exact converts_of_joinable values leftReduction rightReduction joinable

/-- A normalizing type joinable with a Pi head-reduces to a Pi whose parts are
    joinable with the original parts. -/
theorem pi_of_joinable {environment : Environment} (values : LookupValuesClosed environment)
    {type domain codomain normal : Expr} (reduction : Normalizes environment type normal)
    (joinable : Joinable environment type (.pi domain codomain)) :
    ∃ domain' codomain', HeadReduces environment type (.pi domain' codomain') ∧
      Joinable environment domain' domain ∧ Joinable environment codomain' codomain ∧
      ∃ domainNormal, Normalizes environment domain' domainNormal := by
  obtain ⟨joined, typeJoined, piJoined⟩ := joinable
  obtain ⟨a, normalA, joinedA⟩ := par_star_confluent values (normalization_par_star reduction) typeJoined
  have fixed := normal_form_par_star_fixed normalA (normalization_yields_normal_form reduction)
  subst fixed
  obtain ⟨domainNormal, codomainNormal, shape, domainMany, codomainMany⟩ :=
    par_star_from_pi (par_star_trans piJoined joinedA) rfl
  subst shape
  cases reduction with
  | pi head domainReduction codomainReduction =>
    exact ⟨_, _, head, ⟨domainNormal, normalization_par_star domainReduction, domainMany⟩,
      ⟨codomainNormal, normalization_par_star codomainReduction, codomainMany⟩, ⟨_, domainReduction⟩⟩

/-- A normalizing type joinable with a sort head-reduces to that same sort. -/
theorem sort_of_joinable {environment : Environment} (values : LookupValuesClosed environment)
    {type normal : Expr} {level : Nat} (reduction : Normalizes environment type normal)
    (joinable : Joinable environment type (.sort level)) : HeadReduces environment type (.sort level) := by
  obtain ⟨joined, typeJoined, sortJoined⟩ := joinable
  obtain ⟨a, normalA, joinedA⟩ := par_star_confluent values (normalization_par_star reduction) typeJoined
  have fixed := normal_form_par_star_fixed normalA (normalization_yields_normal_form reduction)
  subst fixed
  have shape := par_star_from_sort (par_star_trans sortJoined joinedA) rfl
  subst shape
  cases reduction with
  | sort head => exact head

/-! ## The normalization premise -/

/-- Inferred types, and terms with a sort, have normal forms in valid contexts.
    This is the open normalization obligation; it is a premise, not a theorem. -/
structure TypeNormalization (environment : Environment) : Prop where
  inferred : ∀ {context expression type}, ContextValid environment context →
    Infers environment context expression type → ∃ normal, Normalizes environment type normal
  sorted : ∀ {context expression level}, ContextValid environment context →
    HasSort environment context expression level → ∃ normal, Normalizes environment expression normal

/-! ## Typed substitution -/

/-- Substitute through the binders newer than the selected slot. Each entry is
    expressed in its own outer tail, so its cutoff is the number of entries
    between it and the selected slot. -/
def substContext (replacement : Expr) : Context → Context
  | [] => []
  | entry :: rest => substitute replacement rest.length entry :: substContext replacement rest

theorem substContext_length (replacement : Expr) (newer : Context) :
    (substContext replacement newer).length = newer.length := by
  induction newer with
  | nil => rfl
  | cons _ rest ih => exact congrArg Nat.succ ih

private theorem source_length (newer outer : Context) (selected : Expr) :
    (newer ++ selected :: outer).length = outer.length + newer.length + 1 := by
  rw [length_append_exact]
  change newer.length + (outer.length + 1) = _
  rw [Nat.add_comm newer.length, Nat.add_right_comm]

private theorem target_length (replacement : Expr) (newer outer : Context) :
    (substContext replacement newer ++ outer).length = outer.length + newer.length := by
  rw [length_append_exact, substContext_length, Nat.add_comm]

private theorem lookup_append_after {α : Type} (xs ys : List α) (index : Nat) :
    lookup (xs ++ ys) (xs.length + index) = lookup ys index := by
  induction xs with
  | nil =>
    change lookup ys (0 + index) = lookup ys index
    rw [Nat.zero_add]
  | cons head rest ih =>
    change lookup (head :: (rest ++ ys)) (rest.length + 1 + index) = lookup ys index
    rw [Nat.add_right_comm]
    exact ih

private theorem substContext_lookup (replacement : Expr) {newer : Context} {index : Nat} {entry : Expr}
    (found : lookup newer index = some entry) :
    ∃ gap, newer.length = gap + (index + 1) ∧
      lookup (substContext replacement newer) index = some (substitute replacement gap entry) := by
  induction newer generalizing index with
  | nil => cases found
  | cons head rest ih =>
    cases index with
    | zero =>
      change some head = some entry at found
      cases found
      exact ⟨rest.length, rfl, rfl⟩
    | succ index =>
      obtain ⟨gap, length, targetFound⟩ := ih (index := index) found
      exact ⟨gap, congrArg Nat.succ length, targetFound⟩

theorem substitution_scope_available {environment : Environment} {newer outer : Context}
    {selected replacement expression : Expr}
    (replacementScope : ScopedAvailable environment outer.length replacement)
    (expressionScope : ScopedAvailable environment (newer ++ selected :: outer).length expression) :
    ScopedAvailable environment (substContext replacement newer ++ outer).length
      (substitute replacement newer.length expression) := by
  rw [target_length]
  rw [source_length] at expressionScope
  exact ⟨substitute_scope expression replacement outer.length newer.length expressionScope.1 replacementScope.1,
    substitution_preserves_available expressionScope.2 replacementScope.2 _⟩

private theorem substitution_aux {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {outer : Context} {selected replacement actual : Expr}
    (replacementTyping : Infers environment outer replacement actual)
    (replacementConversion : Converts environment actual selected)
    (replacementScope : ScopedAvailable environment outer.length replacement)
    {context : Context} {expression type : Expr} (inference : Infers environment context expression type) :
    ∀ {newer : Context}, context = newer ++ selected :: outer →
      ContextValid environment (substContext replacement newer ++ outer) →
      ScopedAvailable environment context.length expression →
      ∃ type', Infers environment (substContext replacement newer ++ outer)
          (substitute replacement newer.length expression) type' ∧
        Joinable environment type' (substitute replacement newer.length type) := by
  have values := lookup_values_closed_of_certified certified
  induction inference using Infers.rec (motive_2 := fun context expression level _ =>
    ∀ {newer : Context}, context = newer ++ selected :: outer →
      ContextValid environment (substContext replacement newer ++ outer) →
      ScopedAvailable environment context.length expression →
      HasSort environment (substContext replacement newer ++ outer)
        (substitute replacement newer.length expression) level) with
  | sort =>
    intro newer _ _ _
    exact ⟨_, .sort _ _, joinable_refl _ _⟩
  | @var context index domain found =>
    intro newer same valid _
    subst same
    rcases Nat.lt_or_ge index newer.length with below | atLeast
    · obtain ⟨entry, entryFound⟩ := at_exists_of_lt newer index below
      have widened := at_append_preserves newer (selected :: outer) index entry entryFound
      have domainFound : lookup newer index = some domain := by
        rw [found] at widened
        rw [entryFound]
        exact widened.symm
      obtain ⟨gap, length, targetFound⟩ := substContext_lookup replacement domainFound
      rw [substitute_var_below _ _ _ below]
      refine ⟨_, .var (at_append_preserves _ outer _ _ targetFound), ?_⟩
      have shifted : substitute replacement (gap + (index + 1)) (lift (index + 1) 0 domain) =
          lift (index + 1) 0 (substitute replacement gap domain) :=
        substitute_lift_inside replacement domain gap (index + 1) 0
      rw [length, shifted]
      exact joinable_refl _ _
    · rcases Nat.lt_or_eq_of_le atLeast with above | equal
      · obtain ⟨gap, shape⟩ := exists_eq_add_of_lt_exact above
        subst shape
        have sourceFound : lookup (newer ++ selected :: outer) (newer.length + gap + 1) = lookup outer gap :=
          lookup_append_after newer (selected :: outer) (gap + 1)
        rw [sourceFound] at found
        have targetFound : lookup (substContext replacement newer ++ outer) (newer.length + gap) = some domain := by
          rw [← substContext_length replacement newer, lookup_append_after]
          exact found
        rw [substitute_var_above _ _ _ above, add_sub_cancel_exact _ 1]
        refine ⟨_, .var targetFound, ?_⟩
        have past : substitute replacement newer.length (lift (newer.length + gap + 1 + 1) 0 domain) =
            lift (newer.length + gap + 1) 0 domain :=
          substitute_lift_past replacement domain newer.length (newer.length + gap + 1) 0
            (Nat.le_trans (Nat.le_add_right _ gap) (Nat.le_succ _))
        rw [past]
        exact joinable_refl _ _
      · subst equal
        have selectedFound : lookup (newer ++ selected :: outer) newer.length = some selected :=
          lookup_append_after newer (selected :: outer) 0
        rw [selectedFound] at found
        cases found
        obtain ⟨typed, converts⟩ := substitution_hit certified (newer := substContext replacement newer) valid
          replacementTyping replacementConversion
        rw [substContext_length] at typed converts
        exact ⟨_, typed, joinable_of_converts converts⟩
  | @const context name binding found =>
    intro newer _ _ _
    refine ⟨binding.ty, .const found, ?_⟩
    rw [substitute_closed binding.ty replacement _ (certified_lookup_valid certified _ _ found).typeClosed]
    exact joinable_refl _ _
  | @lam context domain body level bodyType _ _ ihDomain ihBody =>
    intro newer same valid scope
    subst same
    obtain ⟨shape, available⟩ := scope
    cases shape with
    | lam domainScoped bodyScoped =>
      have domainSort := ihDomain (newer := newer) rfl valid ⟨domainScoped, available.1⟩
      have extended : ContextValid environment
          (substitute replacement newer.length domain :: (substContext replacement newer ++ outer)) :=
        .cons valid (substitution_scope_available replacementScope ⟨domainScoped, available.1⟩) domainSort
      obtain ⟨bodyType', bodyTyping', joinable⟩ :=
        ihBody (newer := domain :: newer) rfl extended ⟨bodyScoped, available.2⟩
      exact ⟨_, .lam domainSort bodyTyping', joinable_pi_body _ joinable⟩
  | @pi context domain codomain a b _ _ ihDomain ihCodomain =>
    intro newer same valid scope
    subst same
    obtain ⟨shape, available⟩ := scope
    cases shape with
    | pi domainScoped codomainScoped =>
      have domainSort := ihDomain (newer := newer) rfl valid ⟨domainScoped, available.1⟩
      have extended : ContextValid environment
          (substitute replacement newer.length domain :: (substContext replacement newer ++ outer)) :=
        .cons valid (substitution_scope_available replacementScope ⟨domainScoped, available.1⟩) domainSort
      have codomainSort := ihCodomain (newer := domain :: newer) rfl extended ⟨codomainScoped, available.2⟩
      exact ⟨_, .pi domainSort codomainSort, joinable_refl _ _⟩
  | @app context fn arg fnType domain codomain argType _ reduced _ conversion ihFn ihArg =>
    intro newer same valid scope
    subst same
    obtain ⟨shape, available⟩ := scope
    cases shape with
    | app fnScoped argScoped =>
      obtain ⟨fnType', fnTyping', fnJoinable⟩ := ihFn (newer := newer) rfl valid ⟨fnScoped, available.1⟩
      obtain ⟨argType', argTyping', argJoinable⟩ := ihArg (newer := newer) rfl valid ⟨argScoped, available.2⟩
      obtain ⟨_, fnTypeNormal⟩ := normalization.inferred valid fnTyping'
      obtain ⟨_, argTypeNormal⟩ := normalization.inferred valid argTyping'
      have toPi : ParStar environment (substitute replacement newer.length fnType)
          (.pi (substitute replacement newer.length domain) (substitute replacement (newer.length + 1) codomain)) :=
        par_star_substitute values (head_reduction_par_star reduced) replacement newer.length
      obtain ⟨domain', codomain', head', domainJoinable, codomainJoinable, _, domainNormal⟩ :=
        pi_of_joinable values fnTypeNormal (joinable_trans values fnJoinable (joinable_of_par_star toPi))
      have argDomain : Joinable environment argType' domain' :=
        joinable_trans values (joinable_trans values argJoinable
          (joinable_substitute values (joinable_of_converts conversion) replacement newer.length))
          (joinable_symm domainJoinable)
      refine ⟨_, .app fnTyping' head' argTyping' (converts_of_joinable values argTypeNormal domainNormal argDomain), ?_⟩
      rw [substitute_substitute_top]
      exact joinable_substitute values codomainJoinable _ 0
  | @letE context type value body level valueType result _ _ conversion _ ihType ihValue ihBody =>
    intro newer same valid scope
    subst same
    obtain ⟨shape, available⟩ := scope
    cases shape with
    | letE typeScoped valueScoped bodyScoped =>
      have typeSort := ihType (newer := newer) rfl valid ⟨typeScoped, available.1⟩
      obtain ⟨valueType', valueTyping', valueJoinable⟩ :=
        ihValue (newer := newer) rfl valid ⟨valueScoped, available.2.1⟩
      have instantiatedScope : ScopedAvailable environment (newer ++ selected :: outer).length
          (substitute value 0 body) :=
        ⟨substitute_scope body value (newer ++ selected :: outer).length 0 bodyScoped valueScoped,
          substitution_preserves_available available.2.2 available.2.1 0⟩
      obtain ⟨result', bodyTyping', resultJoinable⟩ := ihBody (newer := newer) rfl valid instantiatedScope
      rw [substitute_substitute_top] at bodyTyping'
      obtain ⟨_, valueTypeNormal⟩ := normalization.inferred valid valueTyping'
      obtain ⟨_, typeNormal⟩ := normalization.sorted valid typeSort
      have typeConversion := converts_of_joinable values valueTypeNormal typeNormal
        (joinable_trans values valueJoinable
          (joinable_substitute values (joinable_of_converts conversion) replacement newer.length))
      exact ⟨result', .letE typeSort valueTyping' typeConversion bodyTyping', resultJoinable⟩
  | intro _ reduced ih =>
    rename_i newer same valid scope
    obtain ⟨type', typing', joinable⟩ := ih same valid scope
    obtain ⟨_, typeNormal⟩ := normalization.inferred valid typing'
    have toSort := par_star_substitute values (head_reduction_par_star reduced) replacement newer.length
    exact .intro typing' (sort_of_joinable values typeNormal
      (joinable_trans values joinable (joinable_of_par_star toSort)))

/-- Typed substitution up to joinability, given a valid transported context. -/
theorem substitution_inference {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {newer outer : Context}
    {selected replacement actual expression type : Expr}
    (targetValid : ContextValid environment (substContext replacement newer ++ outer))
    (replacementTyping : Infers environment outer replacement actual)
    (replacementConversion : Converts environment actual selected)
    (replacementScope : ScopedAvailable environment outer.length replacement)
    (inference : Infers environment (newer ++ selected :: outer) expression type)
    (expressionScope : ScopedAvailable environment (newer ++ selected :: outer).length expression) :
    ∃ type', Infers environment (substContext replacement newer ++ outer)
        (substitute replacement newer.length expression) type' ∧
      Joinable environment type' (substitute replacement newer.length type) :=
  substitution_aux certified normalization replacementTyping replacementConversion replacementScope
    inference rfl targetValid expressionScope

/-- Sorts transport with their exact numeric level. -/
theorem substitution_sort {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {newer outer : Context}
    {selected replacement actual expression : Expr} {level : Nat}
    (targetValid : ContextValid environment (substContext replacement newer ++ outer))
    (replacementTyping : Infers environment outer replacement actual)
    (replacementConversion : Converts environment actual selected)
    (replacementScope : ScopedAvailable environment outer.length replacement)
    (sort : HasSort environment (newer ++ selected :: outer) expression level)
    (expressionScope : ScopedAvailable environment (newer ++ selected :: outer).length expression) :
    HasSort environment (substContext replacement newer ++ outer)
      (substitute replacement newer.length expression) level := by
  cases sort with
  | intro inference reduced =>
    have values := lookup_values_closed_of_certified certified
    obtain ⟨type', typing', joinable⟩ := substitution_inference certified normalization targetValid
      replacementTyping replacementConversion replacementScope inference expressionScope
    obtain ⟨_, typeNormal⟩ := normalization.inferred targetValid typing'
    have toSort := par_star_substitute values (head_reduction_par_star reduced) replacement newer.length
    exact .intro typing' (sort_of_joinable values typeNormal
      (joinable_trans values joinable (joinable_of_par_star toSort)))

/-- Removing the selected slot keeps the context valid: every newer annotation
    keeps its exact sort level in its transported tail. -/
theorem substitution_context_valid {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {outer : Context} {selected replacement actual : Expr}
    (replacementTyping : Infers environment outer replacement actual)
    (replacementConversion : Converts environment actual selected)
    (replacementScope : ScopedAvailable environment outer.length replacement) :
    ∀ {newer : Context}, ContextValid environment (newer ++ selected :: outer) →
      ContextValid environment (substContext replacement newer ++ outer) := by
  intro newer
  induction newer with
  | nil =>
    intro valid
    change ContextValid environment (selected :: outer) at valid
    cases valid with
    | cons outerValid _ _ => exact outerValid
  | cons entry rest ih =>
    intro valid
    change ContextValid environment (entry :: (rest ++ selected :: outer)) at valid
    cases valid with
    | cons restValid entryScope entrySort =>
      have targetValid := ih restValid
      exact .cons targetValid (substitution_scope_available replacementScope entryScope)
        (substitution_sort certified normalization targetValid replacementTyping replacementConversion
          replacementScope entrySort entryScope)

/-- Typed substitution: from a valid source context and a replacement whose
    inferred type converts to the selected annotation, the transported context
    is valid and the substituted term infers a type joinable with the
    substituted original type. -/
theorem typed_substitution {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {newer outer : Context}
    {selected replacement actual expression type : Expr}
    (valid : ContextValid environment (newer ++ selected :: outer))
    (replacementTyping : Infers environment outer replacement actual)
    (replacementConversion : Converts environment actual selected)
    (replacementScope : ScopedAvailable environment outer.length replacement)
    (inference : Infers environment (newer ++ selected :: outer) expression type)
    (expressionScope : ScopedAvailable environment (newer ++ selected :: outer).length expression) :
    ContextValid environment (substContext replacement newer ++ outer) ∧
      ∃ type', Infers environment (substContext replacement newer ++ outer)
          (substitute replacement newer.length expression) type' ∧
        Joinable environment type' (substitute replacement newer.length type) := by
  have targetValid := substitution_context_valid certified normalization replacementTyping
    replacementConversion replacementScope valid
  exact ⟨targetValid, substitution_inference certified normalization targetValid replacementTyping
    replacementConversion replacementScope inference expressionScope⟩

/-! ## Subject reduction for weak-head steps -/

/-- One weak-head beta, zeta or delta contraction, possibly under application spines. -/
inductive WeakHeadStep (environment : Environment) : Expr → Expr → Prop where
  | beta (domain body arg) : WeakHeadStep environment (.app (.lam domain body) arg) (substitute arg 0 body)
  | zeta (type value body) : WeakHeadStep environment (.letE type value body) (substitute value 0 body)
  | delta {name binding} : find environment name = some binding →
      WeakHeadStep environment (.const name) binding.value
  | appFn {fn fn'} (arg) : WeakHeadStep environment fn fn' →
      WeakHeadStep environment (.app fn arg) (.app fn' arg)

inductive WeakHeadSteps (environment : Environment) : Expr → Expr → Prop where
  | refl (expression) : WeakHeadSteps environment expression expression
  | step {first middle last} : WeakHeadStep environment first middle → WeakHeadSteps environment middle last →
      WeakHeadSteps environment first last

private theorem weak_head_steps_trans {environment : Environment} {first middle last : Expr}
    (left : WeakHeadSteps environment first middle) (right : WeakHeadSteps environment middle last) :
    WeakHeadSteps environment first last := by
  induction left with
  | refl => exact right
  | step step _ ih => exact .step step (ih right)

private theorem weak_head_steps_app {environment : Environment} {fn fn' : Expr} (arg : Expr)
    (many : WeakHeadSteps environment fn fn') : WeakHeadSteps environment (.app fn arg) (.app fn' arg) := by
  induction many with
  | refl => exact .refl _
  | step first _ ih => exact .step (.appFn arg first) ih

/-- `HeadReduces` is a weak-head reduction sequence. -/
theorem head_reduction_weak_head_steps {environment : Environment} {expression result : Expr}
    (reduction : HeadReduces environment expression result) : WeakHeadSteps environment expression result := by
  induction reduction with
  | sort | var | lam | pi => exact .refl _
  | delta found _ ih => exact .step (.delta found) ih
  | @zeta type value body _ _ ih => exact .step (.zeta type value body) ih
  | @beta fn arg domain body _ _ _ ihFn ihBody =>
    exact weak_head_steps_trans (weak_head_steps_app arg ihFn) (.step (.beta domain body arg) ihBody)
  | app _ _ ih => exact weak_head_steps_app _ ih

theorem weak_head_preserves_scope {environment : Environment} (certified : Certified environment)
    {expression result : Expr} (step : WeakHeadStep environment expression result) {depth : Nat}
    (scope : ScopedAvailable environment depth expression) : ScopedAvailable environment depth result := by
  induction step with
  | beta domain body arg =>
    obtain ⟨shape, available⟩ := scope
    cases shape with
    | app fnScoped argScoped =>
      cases fnScoped with
      | lam _ bodyScoped =>
        exact ⟨substitute_scope body arg depth 0 bodyScoped argScoped,
          substitution_preserves_available available.1.2 available.2 0⟩
  | zeta type value body =>
    obtain ⟨shape, available⟩ := scope
    cases shape with
    | letE _ valueScoped bodyScoped =>
      exact ⟨substitute_scope body value depth 0 bodyScoped valueScoped,
        substitution_preserves_available available.2.2 available.2.1 0⟩
  | delta found =>
    have valid := certified_lookup_valid certified _ _ found
    exact ⟨scoped_monotone _ 0 depth (Nat.zero_le _) valid.valueClosed, valid.valueAvailable⟩
  | appFn arg _ ih =>
    obtain ⟨shape, available⟩ := scope
    cases shape with
    | app fnScoped argScoped =>
      obtain ⟨fnScoped', fnAvailable'⟩ := ih ⟨fnScoped, available.1⟩
      exact ⟨.app fnScoped' argScoped, ⟨fnAvailable', available.2⟩⟩

/-- A closed term typed in the empty context keeps its exact type in every valid context. -/
theorem closed_inference_weaken {environment : Environment} (certified : Certified environment)
    {expression type : Expr} (closedExpression : Closed expression) (closedType : Closed type)
    (inference : Infers environment [] expression type) :
    ∀ {context : Context}, ContextValid environment context → Infers environment context expression type := by
  intro context valid
  induction valid with
  | empty => exact inference
  | cons _ within sort ih =>
    have lifted := inference_lift certified (.here within sort) ih
    rw [lift_closed expression 1 0 closedExpression, lift_closed type 1 0 closedType] at lifted
    exact lifted

/-- Delta preservation uses the certified original value: its inferred type
    normalizes to the stored inferred field, which converts to the declared type. -/
theorem delta_preservation {environment : Environment} (certified : Certified environment)
    {context : Context} {name : List Nat} {binding : Binding} {type : Expr}
    (valid : ContextValid environment context) (found : find environment name = some binding)
    (typing : Infers environment context (.const name) type) :
    type = binding.ty ∧ ∃ actual, Infers environment context binding.value actual ∧
      Normalizes environment actual binding.inferred ∧ Joinable environment actual binding.ty := by
  cases typing with
  | const other =>
    rw [found] at other
    cases other
    have bindingValid := certified_lookup_valid certified _ _ found
    obtain ⟨actual, valueTyping, normalized⟩ := bindingValid.valueDerivation
    have actualScope := valid_context_inference_scope certified .empty valueTyping
      ⟨bindingValid.valueClosed, bindingValid.valueAvailable⟩
    obtain ⟨joined, inferredJoined, declaredJoined⟩ := joinable_of_converts bindingValid.conversion
    exact ⟨rfl, actual, closed_inference_weaken certified bindingValid.valueClosed actualScope.1 valueTyping valid,
      normalized, ⟨joined, par_star_trans (normalization_par_star normalized) inferredJoined, declaredJoined⟩⟩

private theorem weak_head_joinable {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {context : Context} (valid : ContextValid environment context)
    {expression result : Expr} (step : WeakHeadStep environment expression result) :
    ∀ {type}, Infers environment context expression type →
      ScopedAvailable environment context.length expression →
      ∃ type', Infers environment context result type' ∧ Joinable environment type' type := by
  have values := lookup_values_closed_of_certified certified
  induction step with
  | beta domain body arg =>
    intro type typing scope
    obtain ⟨_, bodyType, argType, domainSort, bodyTyping, argTyping, conversion, same⟩ :=
      literal_beta_premises typing
    subst same
    obtain ⟨shape, available⟩ := scope
    cases shape with
    | app fnScoped argScoped =>
      cases fnScoped with
      | lam domainScoped bodyScoped =>
        have extended : ContextValid environment ([] ++ domain :: context) :=
          .cons valid ⟨domainScoped, available.1.1⟩ domainSort
        obtain ⟨_, result⟩ := typed_substitution certified normalization (newer := []) extended argTyping
          conversion ⟨argScoped, available.2⟩ bodyTyping ⟨bodyScoped, available.1.2⟩
        exact result
  | zeta type value body =>
    intro _ typing _
    exact ⟨_, zeta_inference typing, joinable_refl _ _⟩
  | delta found =>
    intro _ typing _
    obtain ⟨same, actual, valueTyping, _, joinable⟩ := delta_preservation certified valid found typing
    subst same
    exact ⟨actual, valueTyping, joinable⟩
  | appFn arg _ ih =>
    intro type typing scope
    cases typing with
    | app fnTyping reduced argTyping conversion =>
      obtain ⟨shape, available⟩ := scope
      cases shape with
      | app fnScoped _ =>
        obtain ⟨fnType', fnTyping', joinable⟩ := ih fnTyping ⟨fnScoped, available.1⟩
        obtain ⟨_, fnTypeNormal⟩ := normalization.inferred valid fnTyping'
        obtain ⟨_, argTypeNormal⟩ := normalization.inferred valid argTyping
        obtain ⟨domain', codomain', head', domainJoinable, codomainJoinable, _, domainNormal⟩ :=
          pi_of_joinable values fnTypeNormal
            (joinable_trans values joinable (joinable_of_par_star (head_reduction_par_star reduced)))
        have argDomain := joinable_trans values (joinable_of_converts conversion) (joinable_symm domainJoinable)
        exact ⟨_, .app fnTyping' head' argTyping (converts_of_joinable values argTypeNormal domainNormal argDomain),
          joinable_substitute values codomainJoinable arg 0⟩

/-- Weak-head subject reduction: the reduct infers a type convertible to the
    original inferred type. -/
theorem weak_head_subject_reduction {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {context : Context} {expression result type : Expr}
    (valid : ContextValid environment context) (step : WeakHeadStep environment expression result)
    (typing : Infers environment context expression type)
    (scope : ScopedAvailable environment context.length expression) :
    ∃ type', Infers environment context result type' ∧ Converts environment type' type := by
  obtain ⟨type', typing', joinable⟩ := weak_head_joinable certified normalization valid step typing scope
  obtain ⟨_, newNormal⟩ := normalization.inferred valid typing'
  obtain ⟨_, oldNormal⟩ := normalization.inferred valid typing
  exact ⟨type', typing', converts_of_joinable (lookup_values_closed_of_certified certified) newNormal oldNormal joinable⟩

private theorem weak_head_steps_aux {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {context : Context} {expression result : Expr}
    (valid : ContextValid environment context) (many : WeakHeadSteps environment expression result) :
    ∀ {type}, Infers environment context expression type →
      ScopedAvailable environment context.length expression →
      ∃ type', Infers environment context result type' ∧ Converts environment type' type := by
  induction many with
  | refl =>
    intro type typing _
    obtain ⟨_, normal⟩ := normalization.inferred valid typing
    exact ⟨type, typing, ⟨_, normal, normal⟩⟩
  | step first _ ih =>
    intro type typing scope
    obtain ⟨middleType, middleTyping, middleConverts⟩ :=
      weak_head_subject_reduction certified normalization valid first typing scope
    obtain ⟨lastType, lastTyping, lastConverts⟩ :=
      ih middleTyping (weak_head_preserves_scope certified first scope)
    exact ⟨lastType, lastTyping,
      converts_trans (lookup_values_closed_of_certified certified) lastConverts middleConverts⟩

theorem weak_head_steps_subject_reduction {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {context : Context} {expression result type : Expr}
    (valid : ContextValid environment context) (many : WeakHeadSteps environment expression result)
    (typing : Infers environment context expression type)
    (scope : ScopedAvailable environment context.length expression) :
    ∃ type', Infers environment context result type' ∧ Converts environment type' type :=
  weak_head_steps_aux certified normalization valid many typing scope

/-- Preservation along the executable head-reduction relation, including beta
    after zeta and delta unfolding. -/
theorem head_reduction_subject_reduction {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {context : Context} {expression result type : Expr}
    (valid : ContextValid environment context) (reduction : HeadReduces environment expression result)
    (typing : Infers environment context expression type)
    (scope : ScopedAvailable environment context.length expression) :
    ∃ type', Infers environment context result type' ∧ Converts environment type' type :=
  weak_head_steps_subject_reduction certified normalization valid
    (head_reduction_weak_head_steps reduction) typing scope

/-- Literal beta, the motivating case: the contractum infers a type convertible
    to the instantiated codomain. -/
theorem literal_beta_subject_reduction {environment : Environment} (certified : Certified environment)
    (normalization : TypeNormalization environment) {context : Context} {domain body arg type : Expr}
    (valid : ContextValid environment context)
    (typing : Infers environment context (.app (.lam domain body) arg) type)
    (scope : ScopedAvailable environment context.length (.app (.lam domain body) arg)) :
    ∃ type', Infers environment context (substitute arg 0 body) type' ∧ Converts environment type' type :=
  weak_head_subject_reduction certified normalization valid (.beta domain body arg) typing scope

end GooseTypedSubstitution
