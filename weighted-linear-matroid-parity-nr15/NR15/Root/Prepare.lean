import NR15.Root.Buckets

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


abbrev Seed (F : Type) := (Grid F × Mask) × Mem ℕ × Stack
def source (v : Seed F) := v.2.2
def up (v : Seed F) := v.2.1
def shade (v : Seed F) := v.1.2
def matrix (v : Seed F) := v.1.1
def adjacent (v : Seed F) := arrows (source v) (up v)
abbrev Packet := (Stack × Stack) × Mem Stack
def parcel (v : Seed F) : Packet := (divide (source v) (shade v),adjacent v)

theorem pay_packet {J : Type} {a : J → Seed F} {T : J → ℝ}
    (b : Budget T) (u : ∀ i, ((source (a i)).1:ℝ) ≤ T i) :
    Paid F a (fun i => parcel (a i)) T := by
  let s := source (F:=F)
  have y : Fixed F s := by unfold s; circuit
  have l := pay_divide y
    (show Fixed F (fun v : Seed F × ℕ => shade v.1 v.2) by circuit) b u
  let g := fun v : (Seed F × ℕ) × Mem Stack =>
    offer v.2 (up v.1.1 ((s v.1.1).2 v.1.2)) ((s v.1.1).2 v.1.2)
  have m := payScan y.fst
    (show Fixed F (fun _ : Seed F => fun _ : ℕ => Stack.zero) by circuit)
    (show Fixed F g by unfold g s; circuit) b u
  let h := fun z : (Seed F × Mem Stack) × ℕ => Stack.push (z.1.2 z.2) (up z.1.1 z.2)
  have q := (Paid.input.pair m).seq (Stack.pay_spread
    (show Fixed F h by unfold h; circuit)
    (show Fixed F (fun z : Seed F × Mem Stack => source z.1) by circuit)
    (show Fixed F (fun _ : Seed F × Mem Stack => fun _ : ℕ => Stack.zero) by circuit) b u)
  exact l.pair q

def onLeft (v : Seed F) (p : Packet) : Init F := ((matrix v,p.1.1),p.1.2)
def onRight (v : Seed F) (p : Packet) : Init F := ((matrix v,p.1.2),p.1.1)
def loom (v : Seed F) (p : Packet) (y z : Chunk F) : Surface F :=
  ((v.1,y,z),(source v,p.2),((source v).1+1,p.1.1.1+1),(source v).1+1)

def Prepare : Row (Seed F) (Plan F) := fun v x t =>
  1 ≤ t ∧ ((source v).1:ℝ) ≤ t ∧ ∃ y z b c,
    Setup (onLeft v (parcel v)) y b ∧ b ≤ t ∧ Setup (onRight v (parcel v)) z c ∧ c ≤ t ∧
    x = ((loom v (parcel v) y z,up v),emptyBank)

theorem pay_prepare : Bill F (Prepare (F:=F)) := by
  apply Bill.uniform
  intro J a b T g
  have t : Budget T := fun i => (g i).1
  choose y z B C d q k m e using fun i => (g i).2.2
  have p := Paid.input.pair (pay_packet t (a:=a) fun i => (g i).2.1)
  have l := (p.thenFixed
    (show Fixed F (fun v : Seed F × Packet => onLeft v.1 v.2) by circuit) t).seq
      ((pay_setup.paid (b:=y) d).mono q)
  have r := (p.thenFixed
    (show Fixed F (fun v : Seed F × Packet => onRight v.1 v.2) by circuit) t).seq
      ((pay_setup.paid (b:=z) k).mono m)
  let w := fun v : (Seed F × Packet) × Tables F =>
    ((loom v.1.1 v.1.2 v.2.1 v.2.2,up v.1.1),emptyBank)
  exact ((p.pair (l.pair r)).thenFixed (show Fixed F w by unfold w; circuit) t).congr
    fun i => (e i).symm

def Decompose : Row (Seed F) Blocks := fun v z t => ∃ x, Prepare v x t ∧ Build x z t

theorem pay_decompose : Bill F (Decompose (F:=F)) :=
  pay_prepare.chain pay_build fun h => h

end NR15.Root.DNS.Spine

