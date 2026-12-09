import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.QuadraticAlgebra.Basic

open scoped BigOperators Matrix

/-- The Temperley–Lieb relations with loop fugacity `ν`, as in (1.6)–(1.8). -/
def FloresPeltolaJonesWenzl.rel (n : ℕ) (ν : ℂ)
    (x y : FreeAlgebra ℂ (Fin (n - 1))) : Prop :=
  (∃ i, x = FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ i ∧
    y = ν • FreeAlgebra.ι ℂ i) ∨
  (∃ i j : Fin (n - 1), (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    x = FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i ∧
    y = FreeAlgebra.ι ℂ i) ∨
  (∃ i j : Fin (n - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
    x = FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j ∧
    y = FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)

abbrev FloresPeltolaJonesWenzl.TL (n : ℕ) (ν : ℂ) := RingQuot (FloresPeltolaJonesWenzl.rel n ν)

/-- The paper's one-based Temperley–Lieb generator. -/
noncomputable def FloresPeltolaJonesWenzl.gen (n : ℕ) (ν : ℂ) (i : ℕ) :
    FloresPeltolaJonesWenzl.TL n ν :=
  if h : 1 ≤ i ∧ i < n then
    RingQuot.mkAlgHom ℂ (FloresPeltolaJonesWenzl.rel n ν) (FreeAlgebra.ι ℂ ⟨i - 1, by omega⟩)
  else 0

/-- The Laurent polynomial for the quantum integer in (1.14). -/
noncomputable def FloresPeltolaJonesWenzl.qint (q : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, q ^ ((k : ℤ) - 1 - 2 * (j : ℤ))

/-- The projector size bound in (1.15). -/
noncomputable def FloresPeltolaJonesWenzl.pbar (q : ℂ) : ℕ∞ :=
  if q = 1 ∨ q = -1 then ⊤ else
    if orderOf (q ^ 2) = 0 then ⊤ else (orderOf (q ^ 2) : ℕ∞)

/-- The size-`s` projector after `a` strands, using recursion (1.23). -/
noncomputable def FloresPeltolaJonesWenzl.jw (q : ℂ) (n a s : ℕ) :
    FloresPeltolaJonesWenzl.TL n (-q - q⁻¹) :=
  Nat.rec 1 (fun k p => p +
    (FloresPeltolaJonesWenzl.qint q k / FloresPeltolaJonesWenzl.qint q (k + 1)) •
    (p * FloresPeltolaJonesWenzl.gen n (-q - q⁻¹) (a + k) * p)) s

/-- The composite projector in (1.29). -/
noncomputable def FloresPeltolaJonesWenzl.compProj (q : ℂ) (σ : List ℕ) :
    FloresPeltolaJonesWenzl.TL σ.sum (-q - q⁻¹) :=
  ((List.range σ.length).map fun i =>
    FloresPeltolaJonesWenzl.jw q σ.sum (σ.take i).sum (σ[i]?.getD 0)).prod

/-- The projected boundary generator in (1.38). -/
noncomputable def FloresPeltolaJonesWenzl.jwGen (q : ℂ) (σ : List ℕ) (i : ℕ) :
    FloresPeltolaJonesWenzl.TL σ.sum (-q - q⁻¹) :=
  FloresPeltolaJonesWenzl.compProj q σ *
    FloresPeltolaJonesWenzl.gen σ.sum (-q - q⁻¹) (σ.take i).sum *
    FloresPeltolaJonesWenzl.compProj q σ

/-- The generation assertion of Flores–Peltola Conjecture 1.2. -/
def wishpool_target_prop : Prop :=
  ∀ q : ℂ, q ≠ 0 → ∀ σ : List ℕ, (∀ s ∈ σ, 0 < s) →
    (∀ s ∈ σ, (s : ℕ∞) < FloresPeltolaJonesWenzl.pbar q) →
    ∀ t : FloresPeltolaJonesWenzl.TL σ.sum (-q - q⁻¹),
      FloresPeltolaJonesWenzl.compProj q σ * t * FloresPeltolaJonesWenzl.compProj q σ ∈
        Algebra.adjoin ℂ (insert (FloresPeltolaJonesWenzl.compProj q σ)
          {u | ∃ i, 1 ≤ i ∧ i < σ.length ∧ u = FloresPeltolaJonesWenzl.jwGen q σ i})
