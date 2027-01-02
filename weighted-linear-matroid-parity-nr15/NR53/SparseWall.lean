import NR53.WallOpen
import NR53.LayerForm

/-! A two-entry record is interpreted by arbitrary scalar tests. A coordinate
can occur twice. No support-vector comparison is a machine instruction. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

section

abbrev Point (F : Type) := Address × F
abbrev Sparse (F : Type) := Point F × Point F
def sample (z : Sparse F) (f : Address → F) := z.1.2*f z.1.1 + z.2.2*f z.2.1

def Codes (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F) (a : ℕ)
    (z : Sparse F) (v : (Λ) → F) : Prop :=
  ∀ f : Address → F, ∀ g : (Λ) → F, (∀ i, Both s Z t a i → f (coord HI.ident i) = g i) →
    sample z f = ∑ i, v i * g i

def basePoint (x : Address) (c : F) : Sparse F := ((x,c),(x,0))

variable {z z' : Sparse F} 
omit [DecidableEq F] in
theorem codes_single {i : (Λ)} (h : Both s Z t a i) (c : F) :
    Codes s Z t a (basePoint (coord HI.ident i) c) (Pi.single i c) := by
  intro f g e
  simp [sample,basePoint,Pi.single_apply,ite_mul,e _ h]

omit [DecidableEq F] in
theorem codes_zero (i : Address) :
    Codes s Z t a (basePoint i 0) (0 : (Λ) → F) := by
  intro f g e
  simp [sample,basePoint]

def cross (w : Atlas F) (z z' : Sparse F) :=
  sample z fun i => sample z' (rootForm w i)

theorem Codes.entry {v₁ v₂ : Node n r N ⊕ Node n r N → F} (h : HI.Capture.Ready s Z t a ds w)
    (l : Codes s Z t a z v₁) (right : Codes s Z t a z' v₂) :
    cross w z z' =
      Ports.form (gradedForm s Z t a (ds.map Step2.pivot)) v₁ v₂ := by
  let B := gradedForm s Z t a (ds.map Step2.pivot)
  unfold cross
  rw [l _ (fun i => ∑ j, v₂ j * B i j) (fun i hi =>
    right _ (B i) (fun j hj => h.graded_entry hi hj))]
  unfold Ports.form
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  change v₁ i * (v₂ j * B i j) = v₁ i * B i j * v₂ j
  ring

theorem fixed_sample {z : X → Sparse F} {f : X → Address → F} (l : Fixed F z)
    (k : ∀ g : X → Address, Fixed F g → Fixed F (fun i => f i (g i))) :
    Fixed F (fun i => sample (z i) (f i)) :=
  (l.fst.snd.mul (k _ l.fst.fst)).add (l.snd.snd.mul (k _ l.snd.fst))

theorem fixed_cross {w : X → Atlas F} {z z' : X → Sparse F} (h : Fixed F w)
    (l : Fixed F z) (r : Fixed F z') :
    Fixed F (fun i => cross (w i) (z i) (z' i)) :=
  fixed_sample (f := fun i j => sample (z' i) (rootForm (w i) j)) l
    (fun j hj => fixed_sample (f := fun i => rootForm (w i) (j i)) r
      (fun _ hk => fixed_rootForm h hj hk))

end

/-! Filter the two physical coefficients before evaluating the alternating
form. This includes empty records and unit columns. -/
section

def parity (x : Address) := if x.1 then 1 else (0:ℕ)

def screen (w : Atlas F) (k b : ℕ) (i : Address) :=
  decide (HI.Capture.color w i = k) && decide (parity i = b)

def shade (w : Atlas F) (k b : ℕ) (z : Point F) : Point F :=
  (z.1, if screen w k b z.1 then z.2 else 0)

def restrict (w : Atlas F) (k b : ℕ) (z : Sparse F) :=
  (shade w k b z.1,shade w k b z.2)

omit [DecidableEq F] in
theorem restricted (w : Atlas F) (k b : ℕ) (z : Sparse F) (f : Address → F) :
    sample (restrict w k b z) f =
      sample z (fun i => if screen w k b i then f i else 0) := by
  simp only [sample,restrict,shade]
  split_ifs <;> simp

theorem Codes.graded {z : Sparse F}
    {q : Coord (Γ) ((Λ) → F) r}
    (h : HI.Capture.Ready s Z t a ds w)
    (c : Codes s Z t a z (argument (readPorts s Z t a).bud (readPorts s Z t a).src q)) :
    Codes s Z t a (restrict w (stage (readPorts s Z t a).start (2*a+1) q)
      (exterior (tipBit s Z t a) q) z) ((readPorts s Z t a).vector q) := by
  intro f g e
  rw [restricted,c _ (fun i => if (readPorts s Z t a).allowed q i then g i else 0)]
  · apply sum_congr rfl
    intro i _
    unfold Ports.vector
    split <;> simp
  · intro i hi
    have bit : parity (coord HI.ident i) = slotSide i := by cases i <;> rfl
    simp only [screen,h.shade hi,bit,Bool.and_eq_true,decide_eq_true_eq,e i hi,Ports.allowed]
    rfl

theorem fixed_shade {w : X → Atlas F} {k b : X → ℕ} {z : X → Point F}
    (h : Fixed F w) (t : Fixed F k) (u : Fixed F b) (v : Fixed F z) :
    Fixed F (fun i => shade (w i) (k i) (b i) (z i)) :=
  v.fst.pair ((((h.snd.snd.get v.fst.snd).clip.eq t).both
    (v.fst.fst.ofBool.eq u)).branch v.snd (.lit 0))

theorem fixed_restrict {w : X → Atlas F} {k b : X → ℕ} {z : X → Sparse F}
    (h : Fixed F w) (t : Fixed F k) (u : Fixed F b) (v : Fixed F z) :
    Fixed F (fun i => restrict (w i) (k i) (b i) (z i)) :=
  (fixed_shade h t u v.fst).pair (fixed_shade h t u v.snd)

end

end NR53.Ladder.Wall
