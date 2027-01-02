import NR15.Flag.RefitRoom
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

variable {a₀ : ι → Replace.Packet F} {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {n₀ N₀ H₀ M₀ : ι → ℕ} {r₀ m₀ : ι → Mem Bool} {q₀ : ι → Mem ℕ}
    {e : Bool} {V : Grid F} {K : Matrix (Fin n) (Fin n) F}

open NR15.Spur

structure Probe (n N H M : ℕ) [NeZero n] (r : Mem Bool)
    (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (d : Fin n → ℕ) (μ : Fin n → Prop) (q : Mem ℕ) (m : Mem Bool) : Prop where
  room : Room n N H κ D m
  raw : Slice.Raw n (fun i => r i.val) κ D p₀
  rank : Compact.Size r n ≤ H*H
  runs : D.1 ≤ N
  active : 0 < M
  short : M ≤ H
  cover : Cover κ d μ M
  limits : ∀ i : Fin n, q i.val = d i
  marks : ∀ i : Fin n, m i.val = true ↔ μ i

def Valid (n N H M : ℕ) (r : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ q : Mem ℕ) (m : Mem Bool) :=
  ∃ (_ : NeZero n), ∃ d μ, Probe n N H M r κ D p₀ d μ q m

def near (n H M : ℕ) (r : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ q : Mem ℕ) (m : Mem Bool) (e : Bool) (V : Grid F) :=
  Slice.material n H M r κ D p₀ (tags n κ D p₀ q m) e V

theorem Probe.model [NeZero n] (a : Probe n N H M r κ D p₀ d μ q m) :
    Slice.Model n N H M r κ D p₀ (Near κ d μ) (tags n κ D p₀ q m) :=
  ⟨a.raw,chosen a.raw a.limits a.marks,a.rank,a.room.tall,a.room.cols,a.runs,
    a.room.rows,a.active,a.short,Or.inl a.cover.narrow⟩

theorem Probe.moved [NeZero n] (a : Probe n N H M r κ D p₀ d μ q m)
    (v : Match.Lined (fun i => r i.val) K V) :
    Match.Lined (fun i => r i.val)
      (Repair.transport (drive e (chain (Reel.step n κ) (Near κ d μ) κ.1)) K)
      (near n H M r κ D p₀ q m e V) := a.model.moved v

theorem Valid.room (a : Valid n N H M r κ D p₀ q m) : Room n N H κ D m := by
  obtain ⟨_,_,_,w⟩ := a
  exact w.room

theorem Valid.bounds (a : Valid n N H M r κ D p₀ q m) :
    Slice.Bounds n N H M r κ D p₀ (tags n κ D p₀ q m) := by
  obtain ⟨s,d,μ,w⟩ := a
  exact ⟨s,_,w.model⟩

def price (δ : ℝ) (N H M : ℕ) := setup N H + Perch.budget δ N H M

abbrev Request (F : Type) := (ℕ × ℕ × ℕ) × Mem Bool × Splice.Strip F × (Mem ℕ × Mem Bool) × Bool × Grid F

def request (n H M : ℕ) (r : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ q : Mem ℕ) (m : Mem Bool) (e : Bool) (V : Grid F) : Request F :=
  ((n,H,M),r,(κ,D,p₀),(q,m),e,V)

theorem paid (u : 0 < δ)
    (a : ∀ i, Valid (n₀ i) (N₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i) (p₁ i) (q₀ i) (m₀ i))
    (e : ι → Bool) (V : ι → Grid F) :
    Paid F (fun i => request (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) (e i) (V i))
      (fun i => near (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) (e i) (V i))
      (fun i => price δ (N₀ i) (H₀ i) (M₀ i)) := by
  let B := fun i => price δ (N₀ i) (H₀ i) (M₀ i)
  let X := fun i => request (n₀ i) (H₀ i) (M₀ i) (r₀ i) (a₀ i) (D₀ i)
        (p₁ i) (q₀ i) (m₀ i) (e i) (V i)
  have x := Paid.input (F:=F) (a:=X) (T:=B)
  have y := x.snd.snd.fst
  have w := ((x.fst.fst.pair y.fst).pair y.snd).pair x.snd.snd.snd.fst
  have b := w.seq ((paid_tags (fun i => (a i).room) p₁ q₀).mono
      (fun i => le_add_of_nonneg_right (zero_le_one.trans ((a i).bounds.costly u.le).1)))
  exact (x.fst.pair (x.snd.fst.pair ((y.pair b).pair x.snd.snd.snd.snd))).seq
    ((Slice.paid_material u (fun i => (a i).bounds) e V).mono
      (fun _ => le_add_of_nonneg_left (zero_le_one.trans (setup_one ..))))

end NR15.Flag.Refit
