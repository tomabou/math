import FastLDMI.Arms.TF.Best
import FastLDMI.Arms.Pierce

/-! The two ordinary coordinates at the end and the two singleton
coordinates at the start. In the latter case their mutual entry can
be arbitrary, including after a principal pivot. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}


theorem end_pair (c : Clean h B s) (m : p ∈ s)
    (w : h r = h p) (n : r ≠ p) :
    Twin B {p,r} (Star.unitVec K p) (Star.unitVec K r) := by
  have mr := c.whole p m r w
  have z := c.broken (t:={p,r}) (insert_subset m (singleton_subset_iff.mpr mr))
    (c.binary.double w n) (insert_nonempty ..)
  have basis (a : V) (l : a ∈ ({p,r} : Finset V)) :
      Null B {p,r} (Star.unitVec K a) := by
    refine ⟨?_,?_⟩
    · intro i g
      have k : i ≠ a := fun d => g (d.symm ▸ l)
      simp [k]
    intro i y
    change B i ⬝ᵥ Star.unitVec K a = 0
    rw [Star.dot_unit]
    simp only [mem_insert,mem_singleton] at l y
    rcases l with rfl|rfl <;> rcases y with rfl|rfl <;>
      exact c.internal (by assumption) (by first | rfl | assumption | symm;assumption)
  have u := basis p (by simp)
  have v := basis r (by simp)
  refine ⟨u.1,v.1,fun f g => ?_⟩
  rw [z.test]
  constructor
  · intro q
    refine wedge_ne u v ?_ q ?_
    · intro l a t
      exact ⟨by simpa [n] using congrFun t r,by simpa [n.symm] using congrFun t p⟩
    intro e
    simpa using congrFun e p
  intro o x b q l
  have eq : x = x p • Star.unitVec K p + x r • Star.unitVec K r := by
    funext i
    by_cases a : i=p
    · subst i;simp [n.symm]
    by_cases m : i=r
    · subst i;simp [n]
    simp [a,m,b.1 i (by simp [a,m])]
  rw [eq] at q l
  obtain ⟨d,e⟩ := wedge_injective _ _ o q l
  rw [eq,d,e,zero_smul,zero_smul,zero_add]

theorem start_pair (c : Broken B q) (w : b ≠ a) (e : a ∉ q) (o : b ∉ q) :
    Reg B ({a,b} ∪ q) ↔ KernelTest B q (B a) (B b) := by
  rw [c.test]
  constructor
  · intro y x p u v
    refine funext (y _ ⟨p.1.mono subset_union_right,?_⟩)
    intro i n
    rcases mem_union.mp n with t|t
    · rcases mem_insert.mp t with rfl|t
      · exact u
      rw [mem_singleton.mp t];exact v
    exact p.2 _ t
  intro y z p
  let x := piece q z
  have eq : z = x + z a • Star.unitVec K a + z b • Star.unitVec K b := by
    ext i
    by_cases t : i = a
    · subst i;simp [x,piece,e,w]
    by_cases r : i = b
    · subst i;simp [x,piece,o,w]
    by_cases n : i ∈ q
    · simp [x,piece,n,t,r]
    simp [x,piece,n,t,r,p.1 i (by simp [n,t,r])]
  have onq (i : V) (m : i ∈ q) :
      (B *ᵥ x) i = (z a • B a + z b • B b) i := by
    have l : B i ⬝ᵥ z = 0 := p.2 _ (mem_union_right _ m)
    rw [eq,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
      Star.dot_unit,Star.dot_unit,c.alt.skew i a,c.alt.skew i b] at l
    change B i ⬝ᵥ x = z a * B a i + z b * B b i
    simp only [smul_eq_mul] at l
    linear_combination l
  obtain ⟨u,m,n⟩ := c.pole (B b)
  obtain ⟨v,t,h⟩ := c.pole (B a)
  have k := functional c.alt m.1 (piece_supp q z) onq
  have j := functional c.alt t.1 (piece_supp q z) onq
  rw [m.2,mul_zero,add_zero] at k
  rw [t.2,mul_zero,zero_add] at j
  have da := (mul_eq_zero.mp k).resolve_right (fun e => n (y _ m.1 e m.2))
  have db := (mul_eq_zero.mp j).resolve_right (fun e => h (y _ t.1 t.2 e))
  rw [da,db,zero_smul,zero_smul,add_zero,add_zero] at eq
  have zq : Supp q z := by rw [eq];exact piece_supp q z
  exact fun i => congrFun (y z ⟨zq,fun j l => p.2 j (mem_union_right _ l)⟩
    (p.2 a (by simp)) (p.2 b (by simp))) i

end
end FastLDMI.Blocking.Route
