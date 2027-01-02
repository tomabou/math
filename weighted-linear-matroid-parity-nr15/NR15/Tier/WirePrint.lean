import NR15.Tier.WireCuts
import NR15.Tier.WireGrid
import NR53.PrintEvaluate

/-! The five numerical input rectangles are direct restrictions of
the same global file. Vertex orientation here is physical, so the
inner tip always has bit true. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F]

abbrev File (F : Type) := Print.File F
def name (f : File F) (b : Bool) (i : ℕ) : Roll.Addr :=
  if i+1 = f.1 then Print.shade f b else (i+1,Print.pivot f i,b)

def extract (f : File F) (a b : ℕ → Roll.Addr) (l m : ℕ) : Grid F :=
  rectangle l m (fun i j => Print.value f (a i) (b j))

def negative (h n : ℕ) (X : Grid F) := rectangle h n (fun i j => -X i j)

def prepare (f : File F) : GridOp.Packet F :=
  let n := width f.2.1
  let r := count f.2.1
  let h := f.1
  let α := name f true
  let β := name f false
  ((r,h,n),extract f α β h h, negative h n (extract f α Roll.ordinary h n),
    extract f β Roll.ordinary h n,extract f β β h h,
    extract f Roll.ordinary Roll.ordinary r n)

variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {n : ℕ} {x : Cabinet F} {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {root : Fin n → Fin n} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {d : Fin (directory x).1 ≃ E}

variable (c : Print.Effective x T D g root M) (u : Print.Full x g d)

include c u in
theorem code (i : Fin ((directory x).1+1)) (b : Bool) :
    name (Print.file x) b i.val =
    Print.address x T g ((Print.book x T).names.extra (Print.order d i) b) := by
  induction i using Fin.lastCases with
  | last =>
    rw [Print.order_last,name,ite_eq_left (show (Fin.last (directory x).1).val + 1 =
      (Print.file x).1 from rfl)]
    cases b <;> rfl
  | cast i =>
    rw [Print.order_cast,name,ite_eq_right
      (show i.castSucc.val+1 ≠ (Print.file x).1 from (Nat.succ_lt_succ i.isLt).ne)]
    have b₁ : Print.pivot (Print.file x) i.castSucc.val = (g (d i)).2.val := (u i).name c.sound
    have t : Print.address x T g ((Print.book x T).names.extra (some (d i)) b) =
        Print.wire x (g (d i)) b := Print.nameEnd _ _
    rw [t,Print.wire,(u i).number c.sound,b₁]
    rfl

theorem original (x : Cabinet F) (T : Board F (Fin n) E V) (g : E → Key n) (i : Fin n) :
    Roll.ordinary i.val = Print.address x T g ((Print.book x T).names.first i) :=
  (Print.nameLeg (T:=T) (x:=x) (g:=g) i).symm

include c u in
theorem printed : GridOp.Printed (Print.book x T) (Print.order d)
    (count x) (prepare (Print.file x)).2 := by
  let F₀ := Print.file x
  have n₀ (i : Fin n) : i.val < width F₀.2.1 := i.isLt.trans_eq c.sound.dim.symm
  have h₀ (i : Fin ((directory x).1+1)) : i.val < F₀.1 := i.isLt
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext i j
    change extract F₀ _ _ F₀.1 F₀.1 i.val j.val = _
    rw [extract,rectangle_in _ (h₀ i) (h₀ j),code c u,code c u]
    exact c.value _ _
  · ext i j
    change negative F₀.1 (width F₀.2.1) (extract F₀ _ _ F₀.1 (width F₀.2.1)) i.val j.val = _
    rw [negative,rectangle_in _ (h₀ i) (n₀ j),extract,rectangle_in _ (h₀ i) (n₀ j),
      code c u,original x T g j,c.value]
    rfl
  · ext i j
    change extract F₀ _ _ F₀.1 (width F₀.2.1) i.val j.val = _
    rw [extract,rectangle_in _ (h₀ i) (n₀ j),code c u,original x T g j]
    exact c.value _ _
  · ext i j
    change extract F₀ _ _ F₀.1 F₀.1 i.val j.val = _
    rw [extract,rectangle_in _ (h₀ i) (h₀ j),code c u,code c u]
    exact c.value _ _
  intro i j m
  change extract F₀ _ _ (count x) (width F₀.2.1) i.val j.val = _
  rw [extract,rectangle_in _ m (n₀ j),original x T g i,original x T g j]
  exact c.value _ _

end NR15.Tier.Wire.Reader
