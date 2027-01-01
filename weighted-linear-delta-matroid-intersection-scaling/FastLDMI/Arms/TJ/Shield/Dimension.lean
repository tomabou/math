import FastLDMI.Arms.TJ.Shield.Lift

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

structure Frame (s D : Finset V) (F : TF.Book V K n) : Prop where
  card : n = s.card
  sub : D ⊆ s
  inject : ∀ r, Supp s r → F.silent r → r = 0
  cut : ∀ r, blank D r → ∃ z, Supp s z ∧ blank D z ∧ ∀ p, z ⬝ᵥ F.arm p = r ⬝ᵥ F.arm p

def probe (s D : Finset V) (F : TF.Book V K n) (u : ℕ → Bool) :
    (↥(s \ D) → K) →ₗ[K] (↥(visible n u) → K) where
  toFun y i := F.testMap (s \ D) y i.val
  map_add' x y := by ext i;simp
  map_smul' a x := by ext i;simp

theorem probe_surjective (p : Frame s D F) (v : spans D F u) :
    Function.Surjective (probe s D F u) := by
  intro x
  let y := fun i : Fin n => if h : i ∈ visible n u then x ⟨i,h⟩ else 0
  have b : ∀ i, u i.val = true → y i = 0 := by
    intro i e
    simp [y,e]
  obtain ⟨r,h,g⟩ := v y b
  obtain ⟨z,m,l,e⟩ := p.cut r h
  let w := fun i : ↥(s \ D) => z i.val
  have k : Book.pad (s \ D) w = z := by
    ext j
    by_cases a : j ∈ s \ D
    · simp [Book.pad,a,w]
    by_cases d : j ∈ s
    · have i : j ∈ D := Classical.byContradiction fun n => a (mem_sdiff.mpr ⟨d,n⟩)
      simp [Book.pad,a,l j i]
    simp [Book.pad,a,m j d]
  refine ⟨w,?_⟩
  ext i
  change Book.pad (s \ D) w ⬝ᵥ F.arm i.val = _
  rw [k,e,g]
  exact dif_pos i.property

theorem probe_injective (p : Frame s D F) (h : ∀ i, u i.val = true → Supp D (F.arm i)) :
    Function.Injective (probe s D F u) := by
  rw [←LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x m
  have g : Book.pad (s \ D) x = 0 := by
    refine p.inject _ (fun i b => by simp [Book.pad,b]) ?_
    intro i
    by_cases e : u i.val = true
    · exact vanish (fun j b => by simp [Book.pad,b]) (h i e)
    exact congrFun (LinearMap.mem_ker.mp m)
      ⟨i,mem_visible.mpr (Bool.eq_false_iff.mpr e)⟩
  change x = 0
  ext i
  simpa [Book.pad,i.property] using congrFun g i.val

theorem hidden (p : Frame s D F) (v : Audit D F u)
    (h : ∀ i, u i.val = true → Supp D (F.arm i)) : Hidden D F u := by
  refine ⟨h,fun i => (v i).mp,?_⟩
  have e := (LinearEquiv.ofBijective (probe s D F u)
    ⟨probe_injective p h,probe_surjective p (realizes v h)⟩).finrank_eq
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at e
  have g := visible_partition n u
  have b := card_sdiff_add_card_eq_card p.sub
  have k := p.card
  omega

end Shield

end
end FastLDMI.Arms.TJ
