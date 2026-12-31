import Rank2.Forest.Lead
import Rank2.Forest.PathRead

/-! Comparing a row with the predicted multiple fixed at the root.
Either coordinate of the root may supply the pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Lead
open Internal Code Run

variable {m : ℕ} {J K : Type} [Field K] [DecidableEq K] {B D : Support m} {T : Tree B}
    {a f : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {i : Fin m}

def ratio (a f : Left m K) (r : Fin m) :=
  if f () (r,0) = 0 then a () (r,1) / f () (r,1) else a () (r,0) / f () (r,0)

def Agrees (a f : Left m K) (r i : Fin m) :=
  row a i = ratio a f r • row f i

instance (a f : Left m K) (r i : Fin m) : Decidable (Agrees a f r i) :=
  inferInstanceAs (Decidable (_ = _))

theorem root_agrees (hl : Live B b) (hc : direct a b T.root = 0) :
    Agrees a (T.predicted C b) T.root T.root := by
  obtain ⟨z,hz⟩ := (kernel (hl _ T.mem)).mp hc
  let f := T.predicted C b
  have hf : row f T.root = perp (col b T.root) := by
    rw [show f = _ from rfl,T.predicted_row _ _ T.mem,T.weight_root,one_smul]
  have hfn : row f T.root ≠ 0 := hf.symm ▸ perp_ne (hl _ T.mem)
  rw [← hf] at hz
  have hh (u : Fin 2) : a () (T.root,u) = z * f () (T.root,u) :=
    congrArg (fun M => M () u) hz
  have hr : ratio a f T.root = z := by
    unfold ratio
    split
    · rename_i he
      have hn : f () (T.root,1) ≠ 0 := by
        intro hu
        apply hfn
        ext ⟨⟩ i
        fin_cases i
        · exact he
        · exact hu
      rw [hh,mul_div_cancel_right₀ _ hn]
    · rename_i he
      rw [hh,mul_div_cancel_right₀ _ he]
  change row a T.root = ratio a f T.root • row f T.root
  rw [hr,hz]

def line (i j : Fin m) : Guide m J := ⟨i,j,only none⟩

theorem root_fails (hd : Inside B D) (hl : Live B b)
    (hn : ¬Agrees a (T.predicted C b) T.root T.root) :
    Double D B a C b R (line T.root T.root) := by
  refine Double.inside hd T.mem T.mem ⟨none,?_⟩
  exact fun he => hn (root_agrees hl (he.single T.root (by simp [line,pairMask])).first)

theorem path_fails (hd : Inside B D) (hl : Live B b) (ho : T.Oriented C b)
    (hr : Agrees a (T.predicted C b) T.root T.root)
    (hi : B i = true) (hn : ¬Agrees a (T.predicted C b) T.root i)
    {n : ℕ} (he : m ≤ 2^n) :
    let j := T.locate (Agrees a (T.predicted C b) T.root) n i
    Double D B a C b R (line (T.parent j) j) := by
  let j := T.locate (Agrees a (T.predicted C b) T.root) n i
  obtain ⟨hj,hne,hf⟩ := ho.locate_failure hl (a := a)
    (x := ratio a (T.predicted C b) T.root)
    (P := Agrees a (T.predicted C b) T.root) (fun _ _ => Iff.rfl) hr hi hn he
  refine Double.inside hd (T.stays _ hj) hj ⟨none,?_⟩
  intro hc
  have ht : Local a C b (pairMask (T.parent j) j) := hc
  apply hf.elim
  · exact fun h => h (ht.single j (by simp [pairMask])).first
  · exact fun h => h (ht.two (i := T.parent j) (j := j) (by simp [pairMask])
      (by simp [pairMask])).ij

variable {A : Wire} {x : A K} {g : Gauge K} {w h : ℕ}
    {p q : Bank A Unit (Line m)}

def quotient (p q : Bank A Unit (Line m)) (r : Fin m) :=
  Code.cond (.isZero (q () (r,0)))
    (.divide (p () (r,1)) (q () (r,1))) (.divide (p () (r,0)) (q () (r,0)))

def compare (p q : Bank A Unit (Line m)) (r i : Fin m) : Code A Flag :=
  let c (j : Fin 2) := Code.isZero (.sub (p () (i,j)) (.mul (quotient p q r) (q () (i,j))))
  bothTrue (c 0) (c 1)

theorem quotient_ok (hp : Delivers g p x a w h) (hq : Delivers g q x f w h)
    (r : Fin m) : Gives g (quotient p q r) x (ratio a f r) (3*w+4) (2*h+2) := by
  have ht : Gives g (if decide (f () (r,0) = 0) then
      (p () (r,1)).divide (q () (r,1)) else (p () (r,0)).divide (q () (r,0)))
      x (ratio a f r) (w+(w+2)) (h+h+2) := by
    by_cases he : f () (r,0) = 0
    · simpa [ratio,he] using (hp () (r,1)).divide (hq () (r,1))
    · simpa [ratio,he] using (hp () (r,0)).divide (hq () (r,0))
  exact ⟨(cond_meets (hq () (r,0)).test ht.meets).weaken (by omega) (by omega),
    ht.small.trans (by omega)⟩

theorem compare_ok (hp : Delivers g p x a w h) (hq : Delivers g q x f w h)
    (r i : Fin m) : Meets ((compare p q r i).run (height g) x)
      (decide (Agrees a f r i)) (10*w+16) (4*h+7) := by
  have hs := quotient_ok hp hq r
  have hc (j : Fin 2) := ((hp () (i,j)).sub (hs.mul (hq () (i,j)))).test
  have ht := bothTrue_meets (hc 0) (hc 1)
  have he : (decide (a () (i,0) - ratio a f r*f () (i,0) = 0) &&
      decide (a () (i,1) - ratio a f r*f () (i,1) = 0)) = decide (Agrees a f r i) := by
    rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    rw [Agrees,sub_eq_zero,sub_eq_zero]
    exact (PathCode.row_eq_iff a (ratio a f r • f) i).symm
  rw [he] at ht
  exact ht.weaken (by omega) (by omega)

end Rank2.Forest.Lead
