import NR15.Canopy.Extract

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}
open NR53.Phys.Reader
open NR53.Phys.Reader.Collect


/-- An earlier component contains a larger index than every index in
any component that includes the later point but excludes the earlier one. -/
def Opposite (L : ℕ → Set (Fin n)) (s : ℕ) (i j a : Fin n) :=
  ∃ t < s, i ∈ L t ∧ j ∉ L t ∧ a ∈ L t

theorem Seq.chase (v : Seq L 0 s) (b : k < l) (c : l < s)
    (u : i ∈ L k) (w : j ∈ L l) (y : i ∉ L l)
    {a : Fin n} (f : Opposite L s j i a) :
    ∃ a', Opposite L s i j a' ∧ a < a' := by
  have h : ∃ t, l ≤ t ∧ t < s ∧ j ∈ L t ∧ i ∉ L t ∧ a ∈ L t := by
    obtain ⟨t,r,p,d,m⟩ := f
    rcases le_total l t with e|e
    · exact ⟨_,e,r,p,d,m⟩
    exact ⟨_,le_rfl,c,w,y,v.nested (Nat.zero_le _) e c p w m⟩
  obtain ⟨t,e,r,p,d,m⟩ := h
  rcases v k t (Nat.zero_le _) (b.trans_le e) r with q|⟨o,_,l₀,g,h,a',i',j'⟩
  · exact (d (q u)).elim
  exact ⟨a',⟨o,l₀.trans r,g u,fun m => Set.disjoint_left.mp h m p,i'⟩,j' a m⟩

theorem decide_first
    {t' : ℕ} {i j : Fin m}
    (v : Seq L 0 s) (w : Seq J 0 t)
    (b : k < l) (c : l < s) (y : e i ∈ L k) (z : e j ∈ L l) (u : e i ∉ L l)
    (q : r < t) (_q' : t' < t) (h : i ∈ J r) (d : j ∈ J t') (a : j ∉ J r)
    (f : ∀ g, Opposite L s (e i) (e j) g → ∃ g', Opposite J t i j g' ∧ g = e g')
    (g : ∀ g, Opposite J t j i g → Opposite L s (e j) (e i) (e g))
    (m₀ : ∀ x x', Opposite J t i j x → Opposite J t j i x' → x < x' → e x < e x') :
    r < t' := by
  by_contra! hz
  have h₁ : t' < r := hz.lt_of_ne (by rintro rfl;exact a d)
  let S := Finset.univ.filter (fun x => Opposite L s (e j) (e i) x)
  have ne : S.Nonempty := ⟨e j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,c,z,u,z⟩⟩
  have b₀ := (Finset.mem_filter.mp (S.max'_mem ne)).2
  obtain ⟨c',p,hc⟩ := v.chase b c y z u b₀
  obtain ⟨j₀,j₁,rfl⟩ := f c' p
  obtain ⟨a',ga,ha⟩ := w.chase h₁ q d h a j₁
  exact (hc.trans (m₀ _ _ j₁ ga ha)).not_ge (Finset.le_max' S _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g _ ga⟩))


end NR15.Canopy
