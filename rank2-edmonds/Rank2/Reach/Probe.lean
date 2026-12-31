import Rank2.Reach.Store

/-! Constructing the current projector and testing it. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix (Line m) (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}
variable {kit : Tools d m} [Fintype J]
variable {Y Z : Matrix (Line m) (Line m) K} {U : Matrix (Line m) Unit K}
    {k : Line m} {f : Line m → Fin m → K}

def project (e : SolveC m) : Code (LMat m) (LMat m) :=
  .call .minusM (Merge.ident T _) (times .arg ((Code.arg.seq e).seq .snd))

def projectH (m G h : ℕ) := 2+dotH m h (pivotH m G h)+3

theorem project_ok (hk : Fits kit w G P Q) (hy : Small g h Y) :
    ∃ r R, Cost g (project kit.solve) Y (projector Y R) (4*w) (projectH m G h) ∧ Pivot Y r R := by
  have he := Cost.arg (show Low g h (LMat m) Y from hy)
  have ht := size_line m
  obtain ⟨r,R,hr,_,hv⟩ := solve_expr he.expr hk.solve ht
  have hp : Cost g ((Code.arg.seq kit.solve).seq .snd) Y R (0+w) (pivotH m G h) := ⟨hv.1,hv.2⟩
  have hi := Merge.identity (I:=T) (A:=LMat m) g Y
  refine ⟨r,R,(hi.matSub (times_ok hk.size ht ht ht he hp)).weaken ?_ le_rfl,hr⟩
  unfold Cost.plusW
  have := area hk.size ht ht (le_refl 9)
  have := area hk.size ht ht (by decide : 1 ≤ 9)
  omega


def prepare (kit : Tools d m) (J : Type) : Code (ReadIn d m J) (Question d m J) :=
  .pair (.seq .fst .fst) (.pair (.seq (.seq .snd .fst) (project kit.solve)) (.seq .fst .snd))

def next (kit : Tools d m) (J : Type) [Fintype J] [Online.Address J] (k : T) : Code (ReadIn d m J) (State m) :=
  .seq (.pair .snd (.seq (prepare kit J) (seek kit J))) (store k)

def nextH (P Q : ℕ[X]) (d m G h : ℕ) :=
  let a := memoryH m G h
  let b := projectH m G a
  a+b+testH P Q d m G b

def nextW (m w : ℕ) := 6*w+seekW m w

theorem next_ok [Online.Address J] (hk : Fits kit w G P Q) (hz : Stage.Alphabet g h z)
    (hb : Small g h B) (hd : Small g h D) (hj : Fintype.card J ≤ dim m)
    (hf : Low g (memoryH m G h) (State m) (Y,f)) (k : T) :
    ∃ r R y U, Cost g (next kit J k) ((z,B,D),Y,f)
      (put Y k U,Function.update f k y) (nextW m w) (nextH P Q d m G h) ∧
      Low g (memoryH m G h) (State m) (put Y k U,Function.update f k y) ∧
      Pivot Y r R ∧ Found z (projector Y R) B D y U := by
  let a := memoryH m G h
  let b := projectH m G a
  let v : ReadIn d m J K := ((z,B,D),Y,f)
  have hi : a ≤ b := by unfold b projectH dotH; omega
  have hj' : h ≤ b := (show h ≤ a by unfold a memoryH; omega).trans hi
  have hz' : Stage.Alphabet g b z := ⟨hz.1,fun i => (hz.2 i).trans hj'⟩
  obtain ⟨r,R,hp,hr⟩ := project_ok hk (show Small g a Y from hf.1)
  have h₁ : Cost g (.seq .fst .fst : Code (ReadIn d m J) _) v z 0 b :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz'.2⟩
  have h₂ : Cost g (.seq .fst .snd : Code (ReadIn d m J) _) v (B,D) 0 b :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb.mono hj',hd.mono hj'⟩
  have h₃ := Cost.snd (A:=Request d m J) (z,B,D) hf
  have hu : Cost g (prepare kit J) v (z,projector Y R,B,D) (4*w) b :=
    (h₁.pair ((h₃.left.seq hp).pair h₂)).weaken (by omega) (by omega)
  obtain ⟨y,U,ht,he⟩ := seek_ok hk hz' (A:=projector Y R) hp.low (hb.mono hj') (hd.mono hj') hj
  have hs := store_ok hk.size hf (he.low hk hz hb hd) k
  refine ⟨r,R,y,U,((h₃.pair (hu.seq ht)).seq hs).weaken ?_ ?_,hs.low,hr,he⟩
  · unfold nextW; omega
  · change max (max a (max b _)) a ≤ a+b+testH P Q d m G b
    omega

end Rank2.Reach
