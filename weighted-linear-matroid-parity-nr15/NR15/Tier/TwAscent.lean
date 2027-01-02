import NR15.Tier.TvAscent

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

open Phys.Bands Branched.Rescan
variable {δ δ' f₀ f₁ : Fin n → ℕ} {x₀ x₁ : Pencil F} {S : Outline F n}

variable {r : Layer F n} {e : Segment} {τ : Account n} {k₀ : ℕ}
open NR15.Watch

variable {y₀ : Atlas F} {ξ ξ' : ℕ → Fin n → F} {book book' : Mem Segment}

variable [NeZero n] {m₀ : Release.Menu n} {X : Set (Fin n)} {Z : Set (Fin n)} {U₀ : Invoice F n}

theorem Restored.connect (l : Restored U₀ g p h K D y₀)
    (a : SoundAt (fun _ => (0:Fin n)) p g K) :
    ∃ N, StageAt U₀.task (fun _ => (0:Fin n)) y₀.1 y₀.2 (transport D K) N ∧
      Uncut.change (transport D K) N = U₀.raw := by
  obtain ⟨N,t,V⟩ := l.table
  refine ⟨N,⟨t.matrix,t.typed,?_,?_,t.tolls⟩,V⟩
  · obtain ⟨I,H,b,B,w,A,f,u,_⟩ := t.listed
    exact ⟨I,H,b,B,w,A,f,u,fun _ _ _ => rfl⟩
  intro i j _ h₁ z₁
  by_cases b : g i = g j
  · exact t.safe _ _ b h₁ z₁
  obtain ⟨k,m,y,w,h'⟩ := transport_trace z₁
  have e' := a _ _ rfl (by rwa [← l.localD _ _ y,← l.localD _ _ w]) h'
  exact e'.trans (add_le_add (l.prices _ _ y) (l.prices _ _ w))

theorem Roots.flat_root (_q : Roots root (currentPin n z) color p (piles n z) K M)
    (i : Fin n) (a : Proper n z) (t : Anchored root z)
    (d : (piles n z i).2.1 = 0) : currentPin n z i = root i := by
  apply Fin.ext
  rw [← a]
  have b := t i
  change savedName (piles n z i) ((Repair.printed z).2.1 i.val) 0 = _ at b
  rwa [savedName,ite_eq_left d.symm] at b

theorem StageAt.permit (w : StageAt τ (fun _ => (0:Fin n)) z v K M)
    (a : (Repair.printed z).1.1 = n) (m : Release.Serves m₀ τ.root X)
    (cl : ∀ i, τ.root i ∈ X ↔ i ∈ X)
    (flat : ∀ i ∉ X, (piles n z i).2.1 = 0) : Release.Permit m₀ τ.root X z := by
  have u := Release.rootbook w
  refine ⟨m,a,?_,flat⟩
  intro i
  by_cases h : (piles n z i).2.1 = 0
  · rw [Roots.flat_root u i w.typed w.tolls.1 h]
    exact cl i
  have m : i ∈ X := Classical.byContradiction fun b => h (flat i b)
  refine iff_of_true ?_ m
  by_contra b
  exact h ((u.valid _).head.mp ((u.top_size i).trans ((u.valid _).head.mpr (flat _ b))))

theorem Restored.permit (l : Restored U₀ g p h K D y₀)
    (t : StageAt U₀.task (fun _ => (0:Fin n)) y₀.1 y₀.2 (transport D K) N)
    (m : Release.Serves m₀ U₀.task.root X)
    (cl : ∀ i, U₀.task.root i ∈ X ↔ i ∈ X)
    (flat : ∀ i ∉ X, (h i).2.1 = 0) (valid : ∀ i, TrueDepth (h i)) :
    Release.Permit m₀ U₀.task.root X y₀.1 := by
  apply t.permit (congrArg Prod.fst l.width) m cl
  intro i b
  have s := l.time i
  have f := flat i b
  have e : Repair.length (h i) = 0 := by
    simp [Repair.length,f,(valid i).head.mpr f]
  have r : (piles n y₀.1 i).1 ≤ Repair.length (piles n y₀.1 i) := Nat.le_add_right _ _
  apply ((Release.rootbook t).valid i).head.mp
  have := abs_nonneg (leafPrice n y₀.1 i - U₀.init i)
  omega

end NR53.Repair.Actual.Middle.Veil
