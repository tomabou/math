import GMP.Tour.Join

/-!
# Charged composition of two movement tables

Each retained breakpoint is located by one binary predecessor search.
The two sorts for the resulting directory are stable binary digit passes.
The price is linear in the total number of old tiles times the bit depth.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode

def compose (a b : Atlas) (L bits : ℕ) :=
  Cost.bind (points a b bits) fun p => arrange p L bits

theorem checkedCompose {E F : Type} [Field F] [DecidableEq F]
    {a b : E → Atlas} {L bits : E → ℕ} (ha : View F a) (hb : View F b)
    (hl : View F L) (ht : View F bits) :
    Checked F (fun z => keep z (compose (a z) (b z) (L z) (bits z))) := by
  have second := checkedArrange (E := E × Points) (.snd .arg)
    (.comp (.fst .arg) hl) (.comp (.fst .arg) ht)
  exact .pipe (checkedPoints ha hb ht) (.output second (.split .fst .arg))

variable {a b : Atlas} {f g u v : ℕ → ℕ} {L bits i x : ℕ} {p : Points}

theorem Combined.breaks (c : Combined a b f g u p) (h : Movement L f g a)
    (k : Movement L u v b) (hx : x < L) :
    Present p false x ↔ Mark a.1 x ∨ Mark b.1 (f x) := by
  constructor
  · rintro ⟨i,hi,eq⟩
    rw [c.size] at hi
    by_cases left : i < a.1.size
    · rw [c.left _ left] at eq
      exact .inl ⟨i,left,eq⟩
    have hj : i-a.1.size < b.1.size := by omega
    rw [show i = a.1.size+(i-a.1.size) by omega,c.right _ hj] at eq
    exact .inr ⟨_,hj,((h.perm.inverse hx (k.forward.bound _ hj)).mpr eq).symm⟩
  · rintro (⟨i,hi,eq⟩ | ⟨j,hj,eq⟩)
    · exact ⟨i,by rw [c.size]; omega,by rw [c.left _ hi]; exact eq⟩
    refine ⟨a.1.size+j,by rw [c.size]; omega,?_⟩
    rw [c.right _ hj,eq,h.perm.left _ hx]

theorem Combined.samples (c : Combined a b f g u p) (h : Movement L f g a)
    (k : Movement L u v b) : Samples L (u ∘ f) p false := by
  refine ⟨(c.breaks h k h.forward.pos).mpr (.inl h.forward.zero),?_,?_,?_⟩
  · intro i hi
    rw [c.size] at hi
    by_cases left : i < a.1.size
    · rw [c.left _ left]
      exact h.forward.bound _ left
    have hj : i-a.1.size < b.1.size := by omega
    rw [show i = a.1.size+(i-a.1.size) by omega,c.right _ hj]
    exact h.perm.backward _ (k.forward.bound _ hj)
  · intro i hi
    rw [c.size] at hi
    by_cases left : i < a.1.size
    · rw [c.left _ left]
      rfl
    have hj : i-a.1.size < b.1.size := by omega
    rw [show i = a.1.size+(i-a.1.size) by omega,c.right _ hj,
      Function.comp_apply,h.perm.right _ (k.forward.bound _ hj)]
  exact fun x hx miss => h.composed k x hx (fun mk => miss ((c.breaks h k hx).mpr mk))

private theorem price {t₁ t₂ n bits : ℕ} (h₁ : t₁ ≤ 9+n*(25+12*bits))
    (h₂ : t₂ ≤ 24+66*n+bits*(84+84*n)) :
    t₁+t₂+1 ≤ 34+91*n+bits*(84+96*n) := by
  exact (Nat.add_le_add (Nat.add_le_add h₁ h₂) (le_refl 1) |>.trans_eq (by ring))

private theorem staged (h : Movement L f g a) (k : Movement L u v b)
    (small : L ≤ 2^bits) (z₁ : Run Points)
    (st : Combined a b f g u z₁.1 ∧ z₁.2 ≤ 9+(a.1.size+b.1.size)*(25+12*bits)) :
    let z := Cost.bind z₁ (fun p => arrange p L bits)
    let n := a.1.size+b.1.size
    Movement L (u ∘ f) (g ∘ v) z.1 ∧ z.1.1.size = n ∧
    (∀ x < L, Mark z.1.1 x ↔ Mark a.1 x ∨ Mark b.1 (f x)) ∧
    z.2 ≤ 34+91*n+bits*(84+96*n) := by
  obtain ⟨c,c₁⟩ := st
  have ha := arrange_spec (h.perm.then_do k.perm) (c.samples h k) small
  simp only [Cost.bind]
  generalize arrange z₁.1 L bits = z at ha ⊢
  obtain ⟨move,s,mk,c₂⟩ := ha
  refine ⟨move,s.trans c.size,fun x hx => (mk x).trans (c.breaks h k hx),?_⟩
  rw [c.size] at c₂
  exact price c₁ c₂

theorem compose_spec (h : Movement L f g a) (k : Movement L u v b)
    (sa : a.1.size ≤ 2^bits) (sb : b.1.size ≤ 2^bits) (small : L ≤ 2^bits) :
    let z := compose a b L bits
    let n := a.1.size+b.1.size
    Movement L (u ∘ f) (g ∘ v) z.1 ∧ z.1.1.size = n ∧
    (∀ x < L, Mark z.1.1 x ↔ Mark a.1 x ∨ Mark b.1 (f x)) ∧
    z.2 ≤ 34+91*n+bits*(84+96*n) := by
  exact staged h k small (points a b bits) (points_spec h k sa sb)

end GMP.Tour
