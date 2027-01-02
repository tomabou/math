import NR15.Flag.GlassOwner
import NR15.Flag.GlassDesk
import NR15.Flag.GlassExpanded
import NR15.Root.MdShelf

/-! Authorize a numerical opening without needing the original physical
form. Only the leg indices, the current tape and the first-contact grid
are copied to the file passed to the algorithm. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

def ingress (z : Mid.Shelf F) (V : Grid F) (d : ℕ) (D : Postorder.Split.Table)
    (p : Mem ℕ) (b : Addr) (h : Mem F) : Desk F :=
  (((((z.width,d),z.old,z.owner,V),z.owner,z.fee),D,p),b,h)

def fill (X : Desk F) (a : Mem ℕ) : Desk F :=
  (((X.pack.row,tab 0 X.pack.width (fun i => X.pack.tags (a i)),X.pack.charges),
    X.pack.2),X.addr,X.mark)

theorem fill_paid (u : ι → Desk F × Mem ℕ) (h : ∀ i, ((u i).1.pack.width:ℝ) ≤ T i)
    (v : Budget T) : Paid F u (fun i => fill (u i).1 (u i).2) T := by
  let Y := Desk F × Mem ℕ
  have c := Fixed.payTab (show Fixed F (fun x : Y => x.1.pack.width) by circuit)
    (.num 0) (show Fixed F (fun x : Y × ℕ => x.1.1.pack.tags (x.1.2 x.2)) by circuit)
    u v h
  exact (Paid.input.pair c).thenFixed
    (show Fixed F (fun x : Y × Mem ℕ =>
      let z := x.1.1
      (((z.pack.row,x.2,z.pack.charges),z.pack.2),z.addr,z.mark)) by circuit) v

structure Known (X : Desk F) (a : Mem ℕ) (e : Reprice.Task (Ordinary.Name p S₀) n)
    (c : Upper (Fin n)) (r : Fin n → Fin n) (π τ : Fin n → ℤ) (w : Fin n → Bool)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Wedge.Form F (Fin n → F)) : Prop where
  width : X.pack.width = n
  small : X.pack.size ≤ n
  color : w = rowBits n X.pack.size
  good : X.pack.Good
  links : ∀ i : Fin n, X.file.root i.val = (r i).val
  paid : ∀ i : Fin n, X.pack.charges i.val = π i
  keys : ∀ i : Fin n, a i.val = (Recording.label e i).val
  sleep : Dormant e r c
  face : Face X.file r c (topForm A A₀) τ Q A₀
  count : X.file.count = c.nodes
  labels : Labels r r c
  surface : Unlit.SurfaceData e X.file c τ A
  marks : Restart.Marks e X.mark
  quiet : UniformGate e X.pack.size

structure Access (c : Upper (Fin n)) (b : Addr) (m₀ : Mem F) (a : Mem ℕ)
    (e : Reprice.Task (Ordinary.Name p S₀) n)
    (π τ : Fin n → ℤ) (w : Fin n → Bool) (A : Wedge.Form F (Fin n → F)) : Prop where
  space : Space (Branched.layout e) c
  outside : ∀ i ∉ c.zone, τ i = π i
  silent : IsolatedRows (Spin.physical A) (dummyRow e)
  zero : ∀ i, dummyRow e i → τ i = 0
  even : ∀ j, τ (Units e j) % 2 = 0
  clear : ∀ j, w (gate e j) = false
  initial : ∀ i : Fin n, a i.val = (Recording.label e i).val
  marks : Restart.Marks e m₀
  names : Names (Branched.layout e) b

end NR15.Flag.Glass
