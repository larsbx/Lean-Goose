# Typed binder-context weakening

`ContextInsertion E k Γ Γ′` inserts at cutoff `k` in a context written
innermost first. At cutoff zero, the annotation must be scoped and have
available constants in its outer tail, and it must have a `HasSort` derivation
there. Crossing a newer entry increments the cutoff and lifts that entry's
annotation at the previous cutoff. Older entries keep their raw annotations.

For a certified environment, [the Lean proof](../formal/lean/ContextWeakening.lean)
establishes the following endpoints.

| Endpoint | Conclusion under `ContextInsertion E k Γ Γ′` |
| --- | --- |
| `inference_lift` | `Infers E Γ t T` gives `Infers E Γ′ (lift 1 k t) (lift 1 k T)`. |
| `sort_lift` | `HasSort E Γ t u` gives `HasSort E Γ′ (lift 1 k t) u`. |
| `ContextInsertion.preserves_valid` | `ContextValid E Γ` gives `ContextValid E Γ′`. |

The variable proof relates the annotation fetched at the new index to the
original annotation after both lookup's lift and the insertion lift. It
commutes those lifts to establish equality of the inferred types. Applications and
lets use a second commutation law. Lifting a substituted expression lifts the
replacement at the outer cutoff and lifts the original body one slot deeper.
Weak-head reductions and common normal forms lift under closed original delta
values. The constant inference case also uses closed declared types. The
certified environment supplies both premises.

The result preserves the literal lifted type. The conversion required by an
application or let is its original comparison, transported by lifting both
normalization derivations to the same lifted result. Context validity uses the
existing `lift_scope` and `lift_preserves_available` lemmas alongside
`sort_lift` for every retained annotation.

## Controls

[The Lean controls](../formal/lean/ContextWeakeningControls.lean) include
insertion of `y : A` between `x : A` and `A : Sort 1`. The raw context changes
from `[var 0, sort 1]` to `[var 1, var 0, sort 1]`. The index of `x` stays at
zero and its inferred type becomes `var 2`. A polymorphic application and a
separate let containing a Pi exercise lifting under binders and through
dependent result types. The stale context `[var 0, var 0, sort 1]` has structural
scope and fails `ContextValid`. Further controls reject a self-reference and a
closed lambda used as a binder annotation. Forged environments supply separate
failures for open declared types and open delta values.

The semantic-environment replay includes closed definitions expressing the
before and after dependent applications, a stale-annotation refusal with
successful retry, and beta and zeta cases with reducible annotations.
These are finite evaluator and native observations of the same examples.

## Typed substitution and subject reduction

[The Lean proof](../formal/lean/TypedSubstitution.lean) works in three layers.

**Confluence, unconditionally.** `Par` is parallel beta/zeta/delta reduction,
with delta unfolding to the raw stored value. Complete developments (`Develops`)
give the diamond property, so `ParStar` is confluent whenever lookup values are
closed. `Joinable` is joinability under `ParStar`. Every `Converts` pair is
joinable, and two normalizing joinable terms convert (`converts_of_joinable`),
which also makes `Converts` transitive among normalizing terms. Normal forms of
the big-step normalizer admit no parallel step.

**Normalization, as a premise.** `Converts` asks for a shared result of the
specific normalizer, and a substitution instance of a convertible pair need not
normalize. `TypeNormalization E` therefore states, as a hypothesis and not an
axiom, that inferred types and sorted terms in valid contexts have normal forms.
It is the open roadmap normalization obligation. The [normalization bridge](normalization.md)
derives it from strong normalization of typed terms and their inferred types.

**Substitution and preservation.** Write the source context as
`newer ++ (A :: outer)` with `k = newer.length`. `substContext r newer`
substitutes through each newer annotation at the number of intervening entries
and leaves the older tail as stored. The replacement infers `R` in `outer` with
`Converts E R A`. The replacement and the substituted term are scoped and
available, which the proof needs to extend the transported context.

| Endpoint | Conclusion, for a certified environment under `TypeNormalization` |
| --- | --- |
| `substitution_context_valid` | `ContextValid` of the source gives `ContextValid` of `substContext r newer ++ outer`. |
| `typed_substitution` | `Infers E Γ t T` gives an inferred type for `substitute r k t` that is `Joinable` with `substitute r k T`. |
| `substitution_sort` | `HasSort E Γ t u` gives `HasSort` of `substitute r k t` at the same level `u`. |
| `weak_head_subject_reduction` | A weak-head beta, zeta or delta step, possibly in function position, preserves inference up to `Converts`. |
| `head_reduction_subject_reduction` | Every `HeadReduces` result infers a type convertible to the original. |
| `delta_preservation` | The stored value infers a type that normalizes to the stored inferred field and joins the declared type. |

The application case recovers a Pi head from the transported function type with
`pi_of_joinable`, compares the argument through the joinable chain, and relates
the codomains after instantiation by substitutivity of `Par`. Sorts use
`sort_of_joinable` and keep their exact level. The let case types the substituted
body directly, as the `Infers` let rule does. The selected variable reuses
`substitution_hit`.

The substitution conclusion is joinability rather than `Converts` because the
substituted original type is not known to normalize. Subject reduction compares
two inferred types in the same valid context, so the premise upgrades its
conclusion to `Converts`. The `literal_beta_requires_conversion` control shows
that an exact equality conclusion would be false.

An inferred-type sort witness, normalization itself, sufficient budgets and
native refinement remain open.
