# Normalization bridge

[`Normalization.lean`](../formal/lean/Normalization.lean) reduces the
`TypeNormalization` premise of [typed substitution](context-weakening.md#typed-substitution-and-subject-reduction)
to a strategy-independent statement, and leaves that statement open.

## What is proved

`Step E` is one beta, zeta or delta contraction at any position, with delta
unfolding to the raw stored value. `StronglyNormalizing E t` is accessibility of
`t` for `Step E`.

| Theorem | Statement |
| --- | --- |
| `accessible_of_strongly_normalizing` | A strongly normalizing term is accessible for steps and immediate subterms together. A step inside a subterm is a step of the whole term (`inside_step`), so a reduct of a subterm is a subterm of a reduct. |
| `head_of_accessible` | Weak-head reduction of an accessible term with available constants has a `HeadReduces` result. |
| `normalizes_of_strongly_normalizing` | A strongly normalizing term with available constants has a `Normalizes` result, when stored values are available. |
| `inference_available` | In a certified environment, a term with an inferred type and that type mention only stored constants, given an available context. |
| `type_normalization_of_strong_normalization` | `TypingStrongNormalization E` gives `TypeNormalization E` for every certified `E`. |

`TypingStrongNormalization E` states that every term with an inferred type in a
valid context, and that inferred type, is strongly normalizing. It is a
premise, not an axiom, and it does not mention the `Normalizes` strategy.

Two controls fix the boundary. `self_application_loop_not_strongly_normalizing`
shows the untyped loop `(λx. x x) (λx. x x)` is not strongly normalizing, so
the premise is not vacuous. `unknown_constant_strongly_normalizing` and
`unknown_constant_has_no_normal_form` show an unknown constant is strongly
normalizing without a `Normalizes` result, so the bridge needs availability.

All 18 required theorems have empty axiom closures.

## What remains: `TypingStrongNormalization`

The typing relation is a subsystem of the calculus of constructions with an
impredicative `Sort 0`, a predicative hierarchy `Sort (n + 1)`, no
cumulativity, transparent `let`, and acyclic global definitions. Strong
normalization of that system is a substantial theorem in its own right.
Comparable kernel formalizations leave it as an assumption: MetaCoq assumes
normalization of PCUIC, and lean4lean does not prove normalization of Lean's
kernel calculus.

Plan, in dependency order:

1. **Untyped closure lemmas.** `StronglyNormalizing` is closed under `Step`,
   subterms, lifting and substitution of a variable by a variable. Key-redex
   expansion: if the contractum and every part a contraction discards are
   strongly normalizing, so is the redex, along an application spine. This
   covers beta with its domain and argument, zeta with its type and value, and
   delta, whose only step is to the stored value.
2. **Saturated sets.** A candidate is a set of strongly normalizing terms that
   is closed under `Step`, contains neutral spines (variable-headed spines with
   strongly normalizing arguments), and is closed under key-redex expansion.
   Candidates form a complete lattice in `Expr → Prop`. Their intersection over
   all candidates interprets the impredicative `Sort 0` products.
3. **Semantic domain by level.** A type at `Sort 0` denotes a candidate. A type
   constructor denotes a function on the denotations of its domain. Universe
   levels index the domain `D : Nat → Type`, defined by recursion on the level,
   so the whole hierarchy lives in one Lean universe and `Prop` impredicativity
   supplies the quantification over candidates. Two standard routes:
   - **Degree classification** (Geuvers 1994, extended to a hierarchy). It
     needs uniqueness of sorts and subject reduction to classify terms. In this
     repository those results are themselves conditional on
     `TypeNormalization`, so the classification must be proved for the
     derivations under consideration, by induction on derivation height, to
     avoid a circle.
   - **Model on raw terms** (Miquel–Werner style, interpreting every raw term
     with a default value for ill-formed parts). It avoids classification but
     must show that the interpretation respects `Converts` and `Par`, using the
     confluence already proved.
4. **Fundamental lemma.** For every derivation of `Infers E Γ t T` and every
   substitution that sends each context entry into its interpretation, the
   substituted `t` lies in the interpretation of `T`, and `T` itself denotes a
   candidate. The `letE` rule types only `substitute v 0 b`, so its case uses
   key-redex expansion with the strong normalization of `type`, `v`, and `b`
   (from `substitute v 0 b`). Delta reads constants through their certified
   stored values, by induction over the certified prefix.
5. **Conclusion.** The identity substitution sends variables to neutral terms,
   so typed terms and their types are strongly normalizing.

The predicative hierarchy is the expensive part. A fixed upper bound on the
universe levels in the environment and context would let the domain stop at a
finite level, but `TypeNormalization` quantifies over all contexts and terms,
so the downstream theorems would need the same bound.
