import Rank2.Forest.PaletteBits

/-! Charged scale construction, including the inactive vertices
in bipartite charts, and a direct quadratic check of the norm identities. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Internal Frag Scan
open Internal.Cut (SelectV PrimeReply)
open Internal.Star (TableW)
variable {m d h : ℕ} {K : Type} [Field K] {W : Cells m K}
    {i j k l o : Fin m} {p q : Fin m → Fin m} {r : Fin m → K} {c : K}
    {half : Bool} {g : Gauge K} {z : Fin d → K} {T : Tariff m} {E : Supply d m}

namespace PaletteBits
open Atomic

variable [DecidableEq K]


def Mode (half : Bool) (W : Cells m K) (p q : Fin m → Fin m) :=
  half = true → Half W ∧ Reduced W p q

def chosen (i : SelectV (Source d m) m) :=
  getGap (Scan.row d m) i ((non d m).read i)

def rootF (half : Bool) (i : Fin m) : Code (Source d m) Scalar :=
  let g := chosen (d := d) (.addr i)
  let j := (nbr d m).atIdx i
  if half then .cond (.isZero g)
    ((getH (Scan.row d m) j (.addr i)).divide (chosen j)) g else g

def scaleF (half : Bool) (o : Fin m) : Code (Source d m) Scalar :=
  let j := (nbr d m).atIdx o
  if half then .lit true else
    ((chosen (.addr o)).mul (chosen j)).divide (getH (Scan.row d m) (.addr o) j)

theorem root_eq (hu : Mode half W p q) (z : Fin d → K) (i : Fin m) :
    val (rootF half i) ((z,W),p,q) = roots half W p q i := by
  cases half
  · rfl
  obtain ⟨hf,hp⟩ := hu rfl
  have hg : Positive W i ↔ gap W i (p i) ≠ 0 :=
    ⟨hf.on (hp.off i),fun h => ⟨_,h⟩⟩
  simp only [rootF,roots,ite_true,val_cond,val_isZero,decide_eq_true_eq,val_divide]
  change (if gap W i (p i) = 0 then H W (q i) i / gap W (q i) (p (q i))
    else gap W i (p i)) = factors W p q i
  rw [factors,hg]
  by_cases h : gap W i (p i) = 0 <;> simp [h]

theorem scale_eq (z : Fin d → K) (W : Cells m K) (p q : Fin m → Fin m) (half : Bool) (o : Fin m) :
    val (scaleF half o) ((z,W),p,q) = scale half W p q o := by
  cases half
  · simp only [scaleF,scale,Bool.false_eq_true,ite_false,val_divide]; rfl
  rfl

def equal (x y : Code (Source d m) Scalar) := Code.isZero (x.sub y)
def norm (x : Code (Source d m) Scalar) := x.mul x

theorem equal_iff (x y : Code (Source d m) Scalar) (a : Source d m K) :
    val (equal x y) a = true ↔ val x a = val y a := by
  rw [equal,val_isZero,val_sub,decide_eq_true_eq,sub_eq_zero]

theorem norm_eq (x : Code (Source d m) Scalar) (a : Source d m K) :
    val (norm x) a = (val x a)^2 := by rw [norm,val_mul,pow_two]

def squareF (half : Bool) (o i j : Fin m) : Code (Source d m) Flag :=
  equal (norm ((getH (Scan.row d m) (.addr i) (.addr j)).mul (scaleF half o)))
    (norm ((rootF half i).mul (rootF half j)))

theorem square_iff (hu : Mode half W p q) (z : Fin d → K) (o i j : Fin m) :
    val (squareF half o i j) ((z,W),p,q) = true ↔
      Square W (roots half W p q) (scale half W p q o) i j := by
  rw [squareF,equal_iff,norm_eq,norm_eq,val_mul,val_mul,root_eq hu,root_eq hu,scale_eq]
  exact Iff.rfl

def fault (W : Cells m K) (r : Fin m → K) (c : K) (i j : Fin m) :=
  (Far W i j ∧ gap W i j ^ 2 ≠ r i ^ 2) ∨ (Edge W i j ∧ ¬Square W r c i j)

def faultF (o i j : Fin m) : Code (Source d m) Flag :=
  let Y := Scan.row d m
  either (both (far Y (.addr i) (.addr j))
    (opposite (equal (norm (getGap Y (.addr i) (.addr j))) (norm (rootF false i)))))
    (both (edge Y (.addr i) (.addr j)) (opposite (squareF false o i j)))

theorem fault_ok (hr : Ready g h z W) (p q : Fin m → Fin m) (o i j : Fin m) :
    Tests g (faultF o i j) ((z,W),p,q)
      (fault W (roots false W p q) (scale false W p q o) i j) 65536 (roof 65536 h) := by
  apply Atomic.test (refs_low hr p q)
  · simp only [faultF,rootF,squareF,scaleF,chosen,equal,norm,Scan.row,non,nbr,
      Bool.false_eq_true,ite_false,far,ne,edge,opposite,either,both,Bridge.Scene.same,
      getGap,getP,getR,getH,box,Code.get,Code.atIdx,Code.divide,Code.mul,Code.sub,cap]
    decide
  have hu : Mode false W p q := by simp [Mode]
  rw [faultF,val_either,val_both,far_iff,val_opposite,equal_iff,norm_eq,norm_eq,root_eq hu,
    val_both,edge_iff,val_opposite,square_iff hu]
  exact Iff.rfl

def missingF (half : Bool) (o i j : Fin m) : Code (Source d m) Flag :=
  let Y := Scan.row d m
  let B := getP Y (.addr j) (.addr i)
  either (.isZero (rootF half i)) (both (edge Y (.addr i) (.addr j))
    (opposite (both (squareF half o i j) (either (.isZero B) (equal B (rootF half i))))))

theorem missing_ok (hu : Mode half W p q) (hr : Ready g h z W) (o i j : Fin m) :
    Tests g (missingF half o i j) ((z,W),p,q)
      (¬Good W (roots half W p q) (scale half W p q o) i j) 65536 (roof 65536 h) := by
  apply Atomic.test (refs_low hr p q)
  · cases half <;> simp only [missingF,squareF,rootF,scaleF,chosen,equal,norm,Scan.row,non,nbr,
      Bool.false_eq_true,ite_false,ite_true,edge,opposite,either,both,getGap,getP,getR,
      getH,box,Code.get,Code.atIdx,Code.divide,Code.mul,Code.sub,cap] <;> decide
  rw [missingF,val_either,val_isZero,root_eq hu,decide_eq_true_eq,val_both,edge_iff,
    val_opposite,val_both,square_iff hu,val_either,val_isZero,decide_eq_true_eq,equal_iff,root_eq hu]
  change (_ ∨ Edge W i j ∧ ¬(_ ∧ (P W j i = 0 ∨ P W j i = _))) ↔ _
  unfold Good
  tauto

end PaletteBits

open PaletteBits

def full_norm (E : Supply d m) : Scan.TestRefs d m :=
  Frag.seek (fun t : Fin m × Fin m => faultF E.o t.1 t.2) (fun _ => stop E.o) (pass E.o)

theorem full_norm_ok [DecidableEq K] (hh : Naji.Homogeneous) (_ha : Available E T false)
    (hr : Ready g h z W) (hw : Standard W) (hg : Naji.Prime (Edge W)) (hs : Straight W)
    (hp : Reduced W p q) (hf : Full W) :
    Executes T g h 100 (full_norm E) ((z,W),p,q)
      (Check W 6 (Magnitude W (fun i => gap W i (p i))
        (coefficient W (fun i => gap W i (p i)) E.o (q E.o)))) := by
  let r := roots false W p q
  let c := scale false W p q E.o
  apply Executes.mono (n := 1+1) _ (by decide)
  apply Executes.find (n := 1) (P := fun t => fault W r c t.1 t.2)
    (fun t => fault_ok hr p q E.o t.1 t.2) (by decide) (count_two m)
  · rintro ⟨i,j⟩ h
    apply decline _
    intro hm
    have hc := magnitude hh hg hw hf hs.ext (hm.silent hw).angles hp.off (hp.on E.o)
    rcases h with ⟨hn,hf⟩|⟨he,hf⟩
    · exact hf (hc.off hn)
    exact hf (hc.on he)
  intro hn
  apply accept _
  refine ⟨fun i => hf (hp.off i),div_ne_zero
    (mul_ne_zero (hf (hp.off E.o)) (hf (hp.off _))) (hp.on E.o),?_,?_⟩
  · intro i j hi
    exact not_not.mp (fun e => hn (i,j) (.inl ⟨hi,e⟩))
  intro i j hi
  exact not_not.mp (fun e => hn (i,j) (.inr ⟨hi,e⟩))

end Rank2.Prime

