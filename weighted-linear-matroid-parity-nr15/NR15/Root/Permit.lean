import NR15.Root.Decision

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def Single (h : I → I) := ∀ i j, h i = h j
structure Frame (K : Matrix I I F) (h : I → I) (δ : I → Finset I) (x : Surface F) : Prop where
  idem : ∀ i, h (h i) = h i
  skew : ∀ i j, K i j = -K j i
  symm : Layers.Symmetric δ
  ratio : (weights x).2 ≤ base x
  split : ¬Single h → (∀ i, ¬Off K (h i)) → ∃ S, Proper h K S

def Permit (K : Matrix I I F) (h : I → I) (χ : I → Bool) (S : Finset I) (g : ℕ) :=
  (g = 0 ∧ ∀ i, i ∈ S ↔ Free K χ h i) ∨
  (g = 1 ∧ Proper h K S ∧ 2*S.card ≤ Fintype.card I ∧ ∃ i ∈ S, χ i = true) ∨
  (g = 2 ∧ S = univ ∧ Single h)

theorem Permit.all {g : ℕ} (u : Permit K h χ S g) : AllOrNone h S := by
  rcases u with ⟨_,p⟩|⟨_,p,_⟩|⟨_,p,_⟩
  · intro i m j s
    apply (p j).mpr
    simpa only [Free,s] using (p i).mp m
  · exact p.2.2.1
  simp [p,AllOrNone]

theorem single_iff [Nonempty I] (p : Prepared K h e χ U k x δ)
    (w : ∀ i, o (e i) = e (h i)) :
    (others (listAll x) o).1 = 0 ↔ Single h := by
  obtain ⟨i,_,z⟩ := mem_image.mp
    (p.all.get (i:=0) (by rw [p.size_eq]; exact Fintype.card_pos))
  rw [others,picked,(take_lists p.all _).2,card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro v
    have b (j) : h j = h i := by
      by_contra n
      exact v (e j) (mem_filter.mpr ⟨named _ _,by simp [← z,w,p.inj.eq_iff,n]⟩)
    exact fun j k => (b j).trans (b k).symm
  intro g j m
  obtain ⟨y,l⟩ := mem_filter.mp m
  obtain ⟨r,_,rfl⟩ := mem_image.mp y
  simp [← z,w,g r i] at l

def freed (e : I → ℕ) (u : Info F) :=
  univ.filter fun i => e i ∈ support u.1.2.1

theorem freedom (p : Prepared K h e χ U k x δ) {y : Output}
    (v : ∀ i, free x o y.2 (e i) = true ↔ Free K χ h i) :
    ∃ S, Parts e S (info ((x,o),d) y).1.2 ∧ (∀ i, i ∈ S ↔ Free K χ h i) := by
  let m := loose x o y.2
  let S := univ.filter fun i => m (e i) = true
  have a : Layers.Flag e S m := fun i => by simp [S]
  refine ⟨S,parts p.all a,fun i => ?_⟩
  rw [← v,free,Stack.spread_on (p.present _)]
  exact (a i).symm

theorem noWhite (p : Prepared K h e χ U k x δ) (u : Frame K h δ x)
    (v : ∀ i, ¬Free K χ h i) (z : Proper h K S) : ∃ i ∈ S, χ i = true := by
  by_contra! n
  obtain ⟨i,m⟩ := z.1
  exact v i (white_free u.idem p.white z m (fun j r => Bool.eq_false_iff.mpr (n j r)))

end NR15.Root.DNS.Spine

