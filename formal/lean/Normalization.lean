import TypedSubstitution

/-!
Strong normalization as the source of the `TypeNormalization` premise.

`TypeNormalization` asks for results of one specific big-step strategy,
`Normalizes`: weak-head reduction followed by normalization of the head's
parts. This file separates termination from that strategy.

1. `Step` is one beta, zeta or delta contraction anywhere in a term.
   `StronglyNormalizing` is accessibility for `Step`.
2. Every strongly normalizing term whose constants are available has a
   `Normalizes` result (`normalizes_of_strongly_normalizing`), for every
   environment whose stored values are available. The proof is by
   well-founded induction over steps and immediate subterms together
   (`accessible_of_strongly_normalizing`).
3. Typed terms and their inferred types are available in valid contexts of
   certified environments (`inference_available`).
4. Hence `TypingStrongNormalization`, the strategy-independent statement that
   typed terms and their inferred types are strongly normalizing, gives
   `TypeNormalization` (`type_normalization_of_strong_normalization`).

`TypingStrongNormalization` itself is the remaining normalization obligation.
It is a premise, never an axiom. Two controls show that it is not vacuous and
that availability is needed: a self-application loop is not strongly
normalizing, and an unknown constant is strongly normalizing without a
`Normalizes` result.
-/
namespace GooseNormalization
open GooseExpressionDag GooseSubstitution GooseTypingConversion
open GooseSemanticEnvironment GooseEnvironmentScope GooseTypedSubstitution

/-! ## Full one-step reduction -/

/-- One beta, zeta or delta contraction at any position. Delta unfolds to the
    raw stored value, as `HeadReduces` and `Par` do. -/
inductive Step (environment : Environment) : Expr → Expr → Prop where
  | beta (domain body arg) : Step environment (.app (.lam domain body) arg) (substitute arg 0 body)
  | zeta (type value body) : Step environment (.letE type value body) (substitute value 0 body)
  | delta {name binding} : find environment name = some binding →
      Step environment (.const name) binding.value
  | appFn {fn fn'} (arg) : Step environment fn fn' → Step environment (.app fn arg) (.app fn' arg)
  | appArg (fn) {arg arg'} : Step environment arg arg' → Step environment (.app fn arg) (.app fn arg')
  | lamDomain {domain domain'} (body) : Step environment domain domain' →
      Step environment (.lam domain body) (.lam domain' body)
  | lamBody (domain) {body body'} : Step environment body body' →
      Step environment (.lam domain body) (.lam domain body')
  | piDomain {domain domain'} (body) : Step environment domain domain' →
      Step environment (.pi domain body) (.pi domain' body)
  | piBody (domain) {body body'} : Step environment body body' →
      Step environment (.pi domain body) (.pi domain body')
  | letType {type type'} (value body) : Step environment type type' →
      Step environment (.letE type value body) (.letE type' value body)
  | letValue (type) {value value'} (body) : Step environment value value' →
      Step environment (.letE type value body) (.letE type value' body)
  | letBody (type value) {body body'} : Step environment body body' →
      Step environment (.letE type value body) (.letE type value body')

inductive Steps (environment : Environment) : Expr → Expr → Prop where
  | refl (expression) : Steps environment expression expression
  | step {first middle last} : Step environment first middle → Steps environment middle last →
      Steps environment first last

/-- Every `Step` sequence from the term is finite. -/
def StronglyNormalizing (environment : Environment) : Expr → Prop :=
  Acc fun after before => Step environment before after

/-! ## Steps and immediate subterms together -/

/-- `inner` is an immediate subterm of `outer`. -/
inductive Subterm : Expr → Expr → Prop where
  | appFn {fn arg} : Subterm fn (.app fn arg)
  | appArg {fn arg} : Subterm arg (.app fn arg)
  | lamDomain {domain body} : Subterm domain (.lam domain body)
  | lamBody {domain body} : Subterm body (.lam domain body)
  | piDomain {domain body} : Subterm domain (.pi domain body)
  | piBody {domain body} : Subterm body (.pi domain body)
  | letType {type value body} : Subterm type (.letE type value body)
  | letValue {type value body} : Subterm value (.letE type value body)
  | letBody {type value body} : Subterm body (.letE type value body)

/-- `inner` is a proper subterm of `outer`. -/
inductive Inside : Expr → Expr → Prop where
  | here {inner outer} : Subterm inner outer → Inside inner outer
  | deeper {inner middle outer} : Subterm inner middle → Inside middle outer → Inside inner outer

/-- One move down: a reduction step, or into an immediate subterm. -/
inductive Below (environment : Environment) : Expr → Expr → Prop where
  | step {before after} : Step environment before after → Below environment after before
  | sub {inner outer} : Subterm inner outer → Below environment inner outer

/-- One or more `Below` moves; the first move leaves `before`. -/
inductive Descends (environment : Environment) : Expr → Expr → Prop where
  | single {after before} : Below environment after before → Descends environment after before
  | trans {after middle before} : Descends environment after middle → Below environment middle before →
      Descends environment after before

/-- A step inside an immediate subterm is a step of the whole term. -/
theorem subterm_step {environment : Environment} {inner outer inner' : Expr}
    (position : Subterm inner outer) (step : Step environment inner inner') :
    ∃ outer', Step environment outer outer' ∧ Subterm inner' outer' := by
  cases position with
  | appFn => exact ⟨_, .appFn _ step, .appFn⟩
  | appArg => exact ⟨_, .appArg _ step, .appArg⟩
  | lamDomain => exact ⟨_, .lamDomain _ step, .lamDomain⟩
  | lamBody => exact ⟨_, .lamBody _ step, .lamBody⟩
  | piDomain => exact ⟨_, .piDomain _ step, .piDomain⟩
  | piBody => exact ⟨_, .piBody _ step, .piBody⟩
  | letType => exact ⟨_, .letType _ _ step, .letType⟩
  | letValue => exact ⟨_, .letValue _ _ step, .letValue⟩
  | letBody => exact ⟨_, .letBody _ _ step, .letBody⟩

theorem inside_step {environment : Environment} {inner outer inner' : Expr}
    (position : Inside inner outer) (step : Step environment inner inner') :
    ∃ outer', Step environment outer outer' ∧ Inside inner' outer' := by
  induction position generalizing inner' with
  | here position =>
    obtain ⟨outer', outerStep, position'⟩ := subterm_step position step
    exact ⟨outer', outerStep, .here position'⟩
  | deeper position _ ih =>
    obtain ⟨middle', middleStep, position'⟩ := subterm_step position step
    obtain ⟨outer', outerStep, inside'⟩ := ih middleStep
    exact ⟨outer', outerStep, .deeper position' inside'⟩

private theorem accessible_inside {environment : Environment} {inner outer : Expr}
    (position : Inside inner outer) (accessible : Acc (Below environment) outer) :
    Acc (Below environment) inner := by
  induction position with
  | here position => exact accessible.inv (.sub position)
  | deeper position _ ih => exact (ih accessible).inv (.sub position)

private theorem accessible_of_parts {environment : Environment} {expression : Expr}
    (reducts : ∀ {after}, Step environment expression after → Acc (Below environment) after)
    (parts : ∀ {inner}, Subterm inner expression → Acc (Below environment) inner) :
    Acc (Below environment) expression := by
  refine .intro expression fun _ below => ?_
  cases below with
  | step step => exact reducts step
  | sub position => exact parts position

/-- Strong normalization makes steps and subterms jointly well founded. A step
    inside a subterm is a step of the whole term, so a reduct of a subterm is a
    subterm of a reduct. -/
theorem accessible_of_strongly_normalizing {environment : Environment} {expression : Expr}
    (normalizing : StronglyNormalizing environment expression) : Acc (Below environment) expression := by
  have accessible : Acc (fun after before => Step environment before after) expression := normalizing
  clear normalizing
  induction accessible with
  | intro outer _ reducts =>
    have stepInside : ∀ {inner}, Inside inner outer → ∀ {inner'}, Step environment inner inner' →
        Acc (Below environment) inner' := by
      intro inner position inner' step
      obtain ⟨outer', outerStep, position'⟩ := inside_step position step
      exact accessible_inside position' (reducts outer' outerStep)
    have inside : ∀ inner, Inside inner outer → Acc (Below environment) inner := by
      intro inner
      induction inner with
      | sort | var | const =>
        intro position
        exact accessible_of_parts (stepInside position) fun part => nomatch part
      | app fn arg ihFn ihArg =>
        intro position
        refine accessible_of_parts (stepInside position) fun part => ?_
        cases part with
        | appFn => exact ihFn (.deeper .appFn position)
        | appArg => exact ihArg (.deeper .appArg position)
      | lam domain body ihDomain ihBody =>
        intro position
        refine accessible_of_parts (stepInside position) fun part => ?_
        cases part with
        | lamDomain => exact ihDomain (.deeper .lamDomain position)
        | lamBody => exact ihBody (.deeper .lamBody position)
      | pi domain body ihDomain ihBody =>
        intro position
        refine accessible_of_parts (stepInside position) fun part => ?_
        cases part with
        | piDomain => exact ihDomain (.deeper .piDomain position)
        | piBody => exact ihBody (.deeper .piBody position)
      | letE type value body ihType ihValue ihBody =>
        intro position
        refine accessible_of_parts (stepInside position) fun part => ?_
        cases part with
        | letType => exact ihType (.deeper .letType position)
        | letValue => exact ihValue (.deeper .letValue position)
        | letBody => exact ihBody (.deeper .letBody position)
    exact accessible_of_parts (fun step => reducts _ step) fun part => inside _ (.here part)

/-- Well-founded induction with a hypothesis for every descendant. -/
theorem descends_induction {environment : Environment} {motive : Expr → Prop}
    (build : ∀ expression, (∀ descendant, Descends environment descendant expression → motive descendant) →
      motive expression)
    {expression : Expr} (accessible : Acc (Below environment) expression) : motive expression := by
  have descendants : ∀ descendant, Descends environment descendant expression → motive descendant := by
    induction accessible with
    | intro outer _ ih =>
      intro descendant descends
      cases descends with
      | single below => exact build descendant (ih descendant below)
      | trans descends below => exact ih _ below descendant descends
  exact build expression descendants

theorem descends_accessible {environment : Environment} {descendant expression : Expr}
    (descends : Descends environment descendant expression) (accessible : Acc (Below environment) expression) :
    Acc (Below environment) descendant := by
  induction descends with
  | single below => exact accessible.inv below
  | trans _ below ih => exact ih (accessible.inv below)

private theorem steps_app_fn {environment : Environment} {fn fn' : Expr} (arg : Expr)
    (steps : Steps environment fn fn') : Steps environment (.app fn arg) (.app fn' arg) := by
  induction steps with
  | refl => exact .refl _
  | step head _ ih => exact .step (.appFn arg head) ih

private theorem steps_step_descends {environment : Environment} {start reduct last : Expr}
    (steps : Steps environment start reduct) (final : Step environment reduct last) :
    Descends environment last start := by
  induction steps with
  | refl => exact .single (.step final)
  | step head _ ih => exact .trans (ih final) (.step head)

private theorem steps_subterm_descends {environment : Environment} {start reduct inner : Expr}
    (steps : Steps environment start reduct) (position : Subterm inner reduct) :
    Descends environment inner start := by
  induction steps with
  | refl => exact .single (.sub position)
  | step head _ ih => exact .trans (ih position) (.step head)

/-! ## Weak-head reduction is full reduction -/

private theorem weak_head_step_full {environment : Environment} {expression result : Expr}
    (step : WeakHeadStep environment expression result) : Step environment expression result := by
  induction step with
  | beta domain body arg => exact .beta domain body arg
  | zeta type value body => exact .zeta type value body
  | delta found => exact .delta found
  | appFn arg _ ih => exact .appFn arg ih

private theorem weak_head_steps_full {environment : Environment} {expression result : Expr}
    (steps : WeakHeadSteps environment expression result) : Steps environment expression result := by
  induction steps with
  | refl => exact .refl _
  | step head _ ih => exact .step (weak_head_step_full head) ih

theorem head_reduction_steps {environment : Environment} {expression result : Expr}
    (reduction : HeadReduces environment expression result) : Steps environment expression result :=
  weak_head_steps_full (head_reduction_weak_head_steps reduction)

/-- `HeadReduces` stops only at sorts, variables, binders and neutral spines. -/
private def HeadShape : Expr → Prop
  | .const _ => False
  | .letE _ _ _ => False
  | .sort _ | .var _ | .app _ _ | .lam _ _ | .pi _ _ => True

private theorem head_shape {environment : Environment} {expression result : Expr}
    (reduction : HeadReduces environment expression result) : HeadShape result := by
  induction reduction with
  | sort | var | lam | pi => trivial
  | delta _ _ ih | zeta _ ih | beta _ _ _ ih => exact ih
  | app _ _ _ => trivial

/-! ## Strongly normalizing terms have `Normalizes` results -/

theorem lookup_values_available_of_certified {environment : Environment} (certified : Certified environment) :
    LookupValuesAvailable environment :=
  fun name binding found => (certified_lookup_valid certified name binding found).valueAvailable

/-- Weak-head reduction of an accessible, available term reaches a head result. -/
theorem head_of_accessible {environment : Environment} (values : LookupValuesAvailable environment)
    {expression : Expr} (accessible : Acc (Below environment) expression) :
    Available environment expression → ∃ result, HeadReduces environment expression result := by
  refine descends_induction
    (motive := fun expression => Available environment expression →
      ∃ result, HeadReduces environment expression result) ?_ accessible
  intro expression below available
  cases expression with
  | sort level => exact ⟨_, .sort level⟩
  | var index => exact ⟨_, .var index⟩
  | lam domain body => exact ⟨_, .lam domain body⟩
  | pi domain body => exact ⟨_, .pi domain body⟩
  | const name =>
    obtain ⟨binding, found⟩ := available
    obtain ⟨result, reduction⟩ := below _ (.single (.step (.delta found))) (values _ _ found)
    exact ⟨result, .delta found reduction⟩
  | letE type value body =>
    obtain ⟨result, reduction⟩ := below _ (.single (.step (.zeta type value body)))
      (substitution_preserves_available available.2.2 available.2.1 0)
    exact ⟨result, .zeta reduction⟩
  | app fn arg =>
    obtain ⟨reduced, fnReduction⟩ := below fn (.single (.sub .appFn)) available.1
    cases reduced with
    | lam domain body =>
      have descends := steps_step_descends (steps_app_fn arg (head_reduction_steps fnReduction))
        (.beta domain body arg)
      have lamAvailable := head_preserves_available values fnReduction available.1
      obtain ⟨result, reduction⟩ := below _ descends
        (substitution_preserves_available lamAvailable.2 available.2 0)
      exact ⟨result, .beta fnReduction reduction⟩
    | sort _ | var _ | const _ | app _ _ | pi _ _ | letE _ _ _ => exact ⟨_, .app fnReduction rfl⟩

/-- The big-step normalizer succeeds on every accessible, available term. -/
theorem normalizes_of_accessible {environment : Environment} (values : LookupValuesAvailable environment)
    {expression : Expr} (accessible : Acc (Below environment) expression) :
    Available environment expression → ∃ result, Normalizes environment expression result := by
  refine descends_induction
    (motive := fun expression => Acc (Below environment) expression → Available environment expression →
      ∃ result, Normalizes environment expression result) ?_ accessible accessible
  intro expression below accessible available
  obtain ⟨reduced, reduction⟩ := head_of_accessible values accessible available
  have path := head_reduction_steps reduction
  have reducedAvailable := head_preserves_available values reduction available
  have part : ∀ {inner}, Subterm inner reduced → Available environment inner →
      ∃ result, Normalizes environment inner result := fun position innerAvailable =>
    have descends := steps_subterm_descends path position
    below _ descends (descends_accessible descends accessible) innerAvailable
  cases reduced with
  | sort level => exact ⟨_, .sort reduction⟩
  | var index => exact ⟨_, .var reduction⟩
  | const name => exact False.elim (head_shape reduction)
  | letE type value body => exact False.elim (head_shape reduction)
  | app fn arg =>
    obtain ⟨_, fnNormal⟩ := part .appFn reducedAvailable.1
    obtain ⟨_, argNormal⟩ := part .appArg reducedAvailable.2
    exact ⟨_, .app reduction fnNormal argNormal⟩
  | lam domain body =>
    obtain ⟨_, domainNormal⟩ := part .lamDomain reducedAvailable.1
    obtain ⟨_, bodyNormal⟩ := part .lamBody reducedAvailable.2
    exact ⟨_, .lam reduction domainNormal bodyNormal⟩
  | pi domain body =>
    obtain ⟨_, domainNormal⟩ := part .piDomain reducedAvailable.1
    obtain ⟨_, bodyNormal⟩ := part .piBody reducedAvailable.2
    exact ⟨_, .pi reduction domainNormal bodyNormal⟩

theorem normalizes_of_strongly_normalizing {environment : Environment}
    (values : LookupValuesAvailable environment) {expression : Expr}
    (normalizing : StronglyNormalizing environment expression) (available : Available environment expression) :
    ∃ result, Normalizes environment expression result :=
  normalizes_of_accessible values (accessible_of_strongly_normalizing normalizing) available

/-! ## Typed terms are available -/

/-- Every context entry mentions only stored constants. -/
def ContextAvailable (environment : Environment) (context : Context) : Prop :=
  ∀ {index entry}, lookup context index = some entry → Available environment entry

private theorem context_available_cons {environment : Environment} {context : Context} {entry : Expr}
    (rest : ContextAvailable environment context) (newest : Available environment entry) :
    ContextAvailable environment (entry :: context) := by
  intro index found foundAt
  cases index with
  | zero =>
    change some entry = some found at foundAt
    cases foundAt
    exact newest
  | succ index =>
    have shifted : lookup context index = some found := foundAt
    exact rest shifted

theorem context_valid_available {environment : Environment} {context : Context}
    (valid : ContextValid environment context) : ContextAvailable environment context := by
  induction valid with
  | empty => intro _ _ found; cases found
  | cons _ within _ ih => exact context_available_cons ih within.2

/-- Substitution only adds constants, so the substituted body's constants
    include the original body's. -/
theorem available_of_substitute {environment : Environment} {replacement : Expr} :
    ∀ (expression : Expr) {cutoff : Nat},
      Available environment (substitute replacement cutoff expression) → Available environment expression := by
  intro expression
  induction expression with
  | sort | var => intro _ _; exact True.intro
  | const name => intro _ available; exact available
  | app fn arg ihFn ihArg =>
    intro cutoff available
    have parts : Available environment
        (.app (substitute replacement cutoff fn) (substitute replacement cutoff arg)) := available
    exact ⟨ihFn parts.1, ihArg parts.2⟩
  | lam domain body ihDomain ihBody =>
    intro cutoff available
    have parts : Available environment
        (.lam (substitute replacement cutoff domain) (substitute replacement (cutoff + 1) body)) := available
    exact ⟨ihDomain parts.1, ihBody parts.2⟩
  | pi domain body ihDomain ihBody =>
    intro cutoff available
    have parts : Available environment
        (.pi (substitute replacement cutoff domain) (substitute replacement (cutoff + 1) body)) := available
    exact ⟨ihDomain parts.1, ihBody parts.2⟩
  | letE type value body ihType ihValue ihBody =>
    intro cutoff available
    have parts : Available environment
        (.letE (substitute replacement cutoff type) (substitute replacement cutoff value)
          (substitute replacement (cutoff + 1) body)) := available
    exact ⟨ihType parts.1, ihValue parts.2.1, ihBody parts.2.2⟩

/-- Typed terms and their inferred types mention only stored constants. -/
theorem inference_available {environment : Environment} (certified : Certified environment)
    {context : Context} {expression type : Expr} (inference : Infers environment context expression type) :
    ContextAvailable environment context →
      Available environment expression ∧ Available environment type := by
  have values := lookup_values_available_of_certified certified
  induction inference using Infers.rec (motive_2 := fun context expression _ _ =>
    ContextAvailable environment context → Available environment expression) with
  | sort => exact fun _ => ⟨trivial, trivial⟩
  | var found => exact fun entries => ⟨trivial, lift_preserves_available (entries found) _ _⟩
  | const found =>
    exact fun _ => ⟨⟨_, found⟩, (certified_lookup_valid certified _ _ found).typeAvailable⟩
  | lam _ _ ihDomain ihBody =>
    intro entries
    have domain := ihDomain entries
    have body := ihBody (context_available_cons entries domain)
    exact ⟨⟨domain, body.1⟩, ⟨domain, body.2⟩⟩
  | pi _ _ ihDomain ihCodomain =>
    intro entries
    have domain := ihDomain entries
    exact ⟨⟨domain, ihCodomain (context_available_cons entries domain)⟩, trivial⟩
  | app _ reduced _ _ ihFn ihArg =>
    intro entries
    have fn := ihFn entries
    have arg := ihArg entries
    have piAvailable := head_preserves_available values reduced fn.2
    exact ⟨⟨fn.1, arg.1⟩, substitution_preserves_available piAvailable.2 arg.1 0⟩
  | letE _ _ _ _ ihType ihValue ihBody =>
    intro entries
    have value := ihValue entries
    have body := ihBody entries
    exact ⟨⟨ihType entries, value.1, available_of_substitute _ body.1⟩, body.2⟩
  | intro _ _ ih entries => exact (ih entries).1

/-! ## The strategy-independent premise -/

/-- Typed terms and their inferred types are strongly normalizing in valid
    contexts. This is the remaining normalization obligation; it is a premise,
    not an axiom, and it does not mention the normalization strategy. -/
structure TypingStrongNormalization (environment : Environment) : Prop where
  terms : ∀ {context expression type}, ContextValid environment context →
    Infers environment context expression type → StronglyNormalizing environment expression
  types : ∀ {context expression type}, ContextValid environment context →
    Infers environment context expression type → StronglyNormalizing environment type

/-- Strong normalization discharges the `TypeNormalization` premise of typed
    substitution and subject reduction for every certified environment. -/
theorem type_normalization_of_strong_normalization {environment : Environment}
    (certified : Certified environment) (normalizing : TypingStrongNormalization environment) :
    TypeNormalization environment :=
  have values := lookup_values_available_of_certified certified
  ⟨fun valid inference =>
    normalizes_of_strongly_normalizing values (normalizing.types valid inference)
      (inference_available certified inference (context_valid_available valid)).2,
   fun valid sorting => by
    cases sorting with
    | intro inference _ =>
      exact normalizes_of_strongly_normalizing values (normalizing.terms valid inference)
        (inference_available certified inference (context_valid_available valid)).1⟩

/-! ## Controls -/

private theorem accessible_irreflexive {α : Type} {relation : α → α → Prop} {value : α}
    (accessible : Acc relation value) : relation value value → False := by
  induction accessible with
  | intro value _ ih => exact fun loop => ih value loop loop

def selfApplication : Expr := .lam (.sort 0) (.app (.var 0) (.var 0))

/-- `(λx. x x) (λx. x x)`, untyped. -/
def selfApplicationLoop : Expr := .app selfApplication selfApplication

theorem self_application_loop_steps_to_itself (environment : Environment) :
    Step environment selfApplicationLoop selfApplicationLoop :=
  Step.beta (.sort 0) (.app (.var 0) (.var 0)) selfApplication

/-- Strong normalization is a real restriction: it fails for untyped terms. -/
theorem self_application_loop_not_strongly_normalizing (environment : Environment) :
    ¬ StronglyNormalizing environment selfApplicationLoop :=
  fun normalizing => accessible_irreflexive normalizing (self_application_loop_steps_to_itself environment)

/-- An unknown constant has no step, so it is strongly normalizing. -/
theorem unknown_constant_strongly_normalizing : StronglyNormalizing [] (.const [0]) :=
  Acc.intro _ fun after reduct => by
    have step : Step [] (.const [0]) after := reduct
    cases step with
    | delta found => cases found

/-- It still has no `Normalizes` result, so the bridge needs availability. -/
theorem unknown_constant_has_no_normal_form : ¬ ∃ result, Normalizes [] (.const [0]) result := by
  intro normalizes
  obtain ⟨_, reduction⟩ := normalizes
  have noHead : ∀ {result}, ¬ HeadReduces [] (.const [0]) result := by
    intro _ head
    cases head with
    | delta found _ => cases found
  cases reduction with
  | sort head => exact noHead head
  | var head => exact noHead head
  | app head _ _ => exact noHead head
  | lam head _ _ => exact noHead head
  | pi head _ _ => exact noHead head

end GooseNormalization
