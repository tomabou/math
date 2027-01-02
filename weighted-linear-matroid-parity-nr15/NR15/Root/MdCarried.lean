import NR15.Root.MdPartial
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L


def running (o : Bool) (n H M : ℕ) (b : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (V : Grid F) :=
  Match.line o n H M b (compressed n κ D p₀ m) e V

variable {M : ℕ} {b₀ : Mem Bool}
namespace Model
variable (z₀ : Model n N H M b₀ κ D p₀ pick m)
include z₀

theorem half_move (o : Bool) {V : Grid F} {e : Bool} (w : Match.Lined (fun i => b₀ i.val) K V) :
    Match.Lined (fun i => b₀ i.val)
      (Match.lane o (drive e (chain (Reel.step n κ) pick κ.1)) K)
      (running o n H M b₀ κ D p₀ m e V) := by
  rw [z₀.chosen.partition.compressed z₀.raw]
  exact z₀.stage.partial_move w
end Model
omit [NeZero n]
variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {M₀ n₀ h₀ N₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}

theorem paid_side (o : Bool) (δ₀ : 0 < δ)
    (z : ∀ i, Bounds (n₀ i) (N₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (f i) (p i) (m₀ i))
    (e : ι → Bool) (V : ι → Grid F) :
    Paid F (fun i => order (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (f i) (p i) (m₀ i)
      (e i) (V i))
      (fun i => running o (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (f i) (p i) (m₀ i) (e i) (V i))
      (fun i => Perch.budget δ (N₀ i) (h₀ i) (M₀ i)) := by
  let T := fun i => Perch.budget δ (N₀ i) (h₀ i) (M₀ i)
  let A := fun i => order (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (f i) (p i) (m₀ i) (e i) (V i)
  have w (i) := (z i).costly δ₀.le
  have q : Budget T := fun i => (w i).1
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have c := (x.fst.fst.pair x.snd.snd.fst).seq
    (paid_compressed _ q (fun i => (w i).2.1) (fun i => (w i).2.2))
  exact (x.fst.pair (x.snd.fst.pair (c.pair x.snd.snd.snd))).seq
    (Match.paid_line o δ₀ (fun i => (z i).legal) e V)

end NR15.Root.Slice

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

open NR53.Wedge.Spin.Deferred.Nested.Cut

variable {M : ℕ} {V₀ : Grid F}
local notation "χ₀" => fun i : Fin n => b₀ i.val
local notation "lower" => heavy n κ b₀ (sort N H a)
local notation "upper" => heavy n κ b₀ (sort N H H)
local notation "low" => scaleAt n κ b₀ D (sort N H a)
local notation "high" => scaleAt n κ b₀ D (sort N H H)


def alternate (o : Bool) (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (e : Bool) (V : Grid F) :=
  running o n H M b κ D p₀ (tags (scaleAt n κ b D (sort N H a))) e V

omit [NeZero n]
variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ M₀ : ι → ℕ} {l₀ : ι → Mem Bool}

theorem paid_alternate (o : Bool) (δ₀ : 0 < δ)
    (v : ∀ i, Exact (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (V : ι → Grid F) (e : ι → Bool) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),e i)) (fun i => alternate o (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (e i) (V i)) (fun i => price δ (N₀ i) (H₀ i) (M₀ i)) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i) (V i),e i)
  let T := fun i => price δ (N₀ i) (H₀ i) (M₀ i)
  let C := fun i => tally δ (N₀ i) (H₀ i) (2*H₀ i*M₀ i)
  have e₁ (i) := (v i).estimate δ 0
  have s (i) : C i ≤ T i := le_add_of_nonneg_right
    (zero_le_one.trans ((v i).valid.costly δ₀.le).1)
  have d (i) : Perch.budget δ (N₀ i) (H₀ i) (M₀ i) ≤ T i :=
    le_add_of_nonneg_left (zero_le_one.trans (e₁ i).high.one)
  have b : Budget T := fun i => (e₁ i).high.one.trans (s i)
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have z := x.fst.fst.fst
  have u := x.fst.fst.snd
  have f₀ : Fixed F (fun x : Only F × ℕ => loadOnly x.1 x.2) := by circuit
  have L (m : ι → ℕ) (h : Paid F A m T) :
      Paid F A (fun i => tags (loadOnly (A i).1 (m i))) T :=
    (x.fst.pair h).seq ((f₀.paid _ b).seq (paid_tags _ N₀
      (fun i => (e₁ i).cols) (fun i => (e₁ i).length) (fun i _ => (v i).boundary)
      (fun i => (e₁ i).high.base_time.trans (s i)) (fun i => (v i).funds.trans (s i))))
  have j := L k₀ z.snd.snd.snd.fst

  have y := (z.fst.pair (z.snd.snd.fst.pair z.snd.snd.snd.snd)).pair
    (u.fst.pair ((u.snd.pair j).pair (x.snd.pair x.fst.snd)))
  exact y.seq ((paid_side o δ₀ (fun i => (v i).wide) e V).mono d)

end NR15.Root.Slice

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Shell
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)
omit [NeZero n]
variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}

def shellLine (o : Bool) (n N H a b M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ : Mem Bool) (e : Bool) (V : Grid F) :=
  running o n H M b₀ κ D p₀ (overOnly κ.1
    (tags (scaleAt n κ b₀ D (sort N H a))) (tags (scaleAt n κ b₀ D (sort N H b)))) e V

theorem paid_shellLine (o : Bool) (δ₀ : 0 < δ)
    (v : ∀ i, Qualified (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (V : ι → Grid F) (e : ι → Bool) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,e i)) (fun i => shellLine o (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (e i) (V i)) (fun i => Slice.price δ (N₀ i) (H₀ i) (M₀ i)) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
    (V i),k₀ i,e i)
  let T := fun i => Slice.price δ (N₀ i) (H₀ i) (M₀ i)
  let C := fun i => Slice.tally δ (N₀ i) (H₀ i) (2*H₀ i*M₀ i)
  have e₁ (i) := (v i).exact.estimate δ 0
  have w (i) := (v i).exact.valid.costly δ₀.le
  have s (i) : C i ≤ T i := le_add_of_nonneg_right (zero_le_one.trans (w i).1)
  have d (i) : Perch.budget δ (N₀ i) (H₀ i) (M₀ i) ≤ T i :=
    le_add_of_nonneg_left (zero_le_one.trans (e₁ i).high.one)
  have b : Budget T := fun i => (e₁ i).high.one.trans (s i)
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have z := x.fst.fst.fst
  have u := x.fst.fst.snd
  have f₀ : Fixed F (fun x : Only F × ℕ => loadOnly x.1 x.2) := by circuit
  have L (m : ι → ℕ) (h : Paid F A m T) :
      Paid F A (fun i => tags (loadOnly (A i).1 (m i))) T :=
    (x.fst.pair h).seq ((f₀.paid _ b).seq (paid_tags _ N₀
      (fun i => (e₁ i).cols) (fun i => (e₁ i).length) (fun i _ => (v i).exact.boundary)
      (fun i => (e₁ i).high.base_time.trans (s i)) (fun i => (v i).exact.funds.trans (s i))))
  have l := L k₀ x.snd.fst
  have j := L h₀ z.snd.snd.snd.fst
  have r := (u.snd.fst.fst.pair (l.pair j)).seq (paid_over b
    (fun i => (base_nat (e₁ i).length).trans ((e₁ i).high.base_time.trans (s i))))
  have y := (z.fst.pair (z.snd.snd.fst.pair z.snd.snd.snd.snd))
  have tm (i) : Match.Room (n₀ i) (f i).1 (T i) :=
    ⟨(w i).2.2.1.trans (d i),(w i).2.2.2.1.trans (d i),(w i).2.2.2.2.trans (d i)⟩
  have c := (z.fst.pair (u.snd.pair r)).seq
    (paid_compressed _ b (fun i => (w i).2.1.trans (d i)) tm)
  exact (y.pair (u.fst.pair (c.pair (x.snd.snd.pair x.fst.snd)))).seq
    ((Match.paid_line o δ₀ (fun i => (v i).legal) e V).mono d)

end NR15.Root.Shell

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tidy
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

open NR15.Tier.Track
variable {c₀ : ℕ → Option ℤ} {w : Set (Fin n) → Prop}
local notation "old₀" => orderTag n κ
local notation "new₀" => orderTag n (clip n κ m)

variable {b₀ m₀ : Mem Bool} {M : ℕ} {V₀ : Grid F}
local notation "χ₀" => fun i : Fin n => b₀ i.val
local notation "high" => heavy n κ b₀ (sort N H a)
local notation "low" => fun k => ¬high k
local notation "book" => shelf n κ D p₀ m
local notation "view" => clip n κ m
local notation "guide" => Data.thin (book)
omit [NeZero n]

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ M₀ Q₀ : ι → ℕ} {l₀ g : ι → Mem Bool}
  {ν : ∀ i, Fin (n₀ i) → Prop}

def flagLine (o : Bool) (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b m : Mem Bool) (e : Bool) (V : Grid F) :=
  let f := mask n N H a κ D b
  let x := (shelf n κ D p₀ f).out
  Match.spanLane o n H b (clip n κ f) x.1 x.2 m e V

theorem paid_flagLine (o : Bool) (δ₀ : 0 < δ)
    (v : ∀ i, Order (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (Q₀ i) (a₀ i)
      (f i) (p i) (l₀ i) (ν i) (g i))
    (V : ι → Grid F) (e : ι → Bool) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),g i,e i)) (fun i => flagLine o (n₀ i) (N₀ i) (H₀ i) (k₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (g i) (e i) (V i)) (fun i => bill δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i)) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
    (V i),g i,e i)
  let T := fun i => bill δ (N₀ i) (H₀ i) (M₀ i) (Q₀ i)
  have q := fun i => charged_budget δ₀ (v i)
  have d := fun i => (v i).exact.estimate δ 0
  let U := fun i => Slice.tally δ (N₀ i) (H₀ i) (2*H₀ i*M₀ i)
  have y : Budget U := fun i => (d i).high.one
  have t : ∀ i, 2*U i ≤ T i := fun i => (q i).2
  have h (i) : U i ≤ T i := by linarith [t i,y i]
  have c := fun i => (v i).exact.funds (δ:=δ)
  have d₀ : Budget T := fun i => (y i).trans (h i)
  have b := fun i => (d i).high.base_time.trans (h i)
  have u (i) : ((a₀ i).1:ℝ) ≤ T i := (base_nat (d i).length).trans (b i)
  have t₀ (i) : ((f i).1:ℝ)*rate (N₀ i) ≤ U i := c i
  have t₁ (i) : ((f i).1:ℝ)+1 ≤ T i := by
    have r := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (f i).1) (line_one (N₀ i))
    have m : ((f i).1:ℝ) ≤ U i := r.trans (t₀ i)
    linarith [t i,y i]
  have t₂ (i) : ((f i).1:ℝ)*((n₀ i:ℝ)+1) ≤ T i := by
    apply le_trans _ ((t₀ i).trans (h i))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans (one_base _))
      (Nat.one_le_cast.mpr (logFactor_pos _)))
    exact add_le_add_left (Nat.cast_le.mpr (d i).cols) _
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have j := x.fst.seq (paid_mask (k₀:=k₀) (fun i => (v i).exact) V b (fun i => (t₀ i).trans (h i)))
  have z := x.fst.fst.fst
  have t := x.fst.fst.snd
  have w := t.snd
  have a₁ := ((z.fst.pair w.fst).pair j).seq (pay_clip _ d₀ u)
  have a₂ := (((z.fst.pair w.fst.fst).pair w.snd).pair j).seq (pay_out _ d₀ u t₁ t₂)
  exact (((z.fst.pair z.snd.snd.fst).pair t.fst).pair (((a₁.pair a₂).pair x.snd.fst).pair
    (x.snd.snd.pair x.fst.snd))).seq ((Match.paid_spanLane o δ₀ (fun i => (v i).valid) e V).mono
      (fun i => (q i).1))

end NR15.Root.Tidy
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Road
open NR15.Root.Shell NR15.Root.Carve
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)


open Tidy
local notation "allSteps" => Filtered.chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)
local notation "level₁" => Filtered.chain (Reel.step n κ) (high₀) (Prod.fst κ)
local notation "level₂" => Filtered.chain (Reel.step n κ) (mid₀) (Prod.fst κ)
local notation "level₃" => Filtered.chain (Reel.step n κ) (attended n κ μ b₀ N H a) (Prod.fst κ)
local notation "level₄" => Filtered.chain (Reel.step n κ) (unmarked n κ μ b₀ N H a) (Prod.fst κ)

variable {side₀ : Bool}

theorem lane_mul :
    Match.lane side₀ (A * B) K = Match.lane side₀ A (Match.lane side₀ B K) := by
  cases side₀ <;> simp [Match.lane,Matrix.mul_assoc]

def lengthMap (n : ℕ) [NeZero n] (N H a : ℕ) (κ : Replace.Packet F) (b₀ : Mem Bool)
    (μ : Fin n → Prop) := (Filtered.chain (Reel.step n κ) (unmarked n κ μ b₀ N H a) κ.1)⁻¹ * Filtered.chain (Reel.step n κ) (fun _ => True) κ.1

def runLane (s : Bool) (n N H a b M : ℕ) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (b₀ m : Mem Bool) (V : Grid F) :=
  let p := Slice.alternate s n N H b M κ D p₀ b₀ true V
  let r := Shell.shellLine s n N H a b M κ D p₀ b₀ true p
  Tidy.flagLine s n N H a κ D p₀ b₀ m true r

variable (y : Permit n N H a b M κ D p₀ b₀)
include y

theorem pieces : lengthMap n N H a κ b₀ μ = (level₃) * ((level₂) * (level₁)) := by
  have u : IsUnit (level₄) := y.raw.charge _
  rw [lengthMap,(over_divides (y₀:=sort N H b) (b₀:=b₀)).split y.raw le_rfl,
    y.middle.split y.raw le_rfl,(Tidy.layers n κ μ b₀ N H a).split y.raw le_rfl,
    Matrix.mul_assoc ((level₄)*(level₃)) (level₂) (level₁),Matrix.mul_assoc (level₄) (level₃),← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u),Matrix.one_mul]

theorem applied (j : Tidy.Order n N H a M Q κ D p₀ b₀ μ m)
    (v : Match.Lined (χ₀) K V₁) :
    Match.Lined (χ₀) (Match.lane side₀ (lengthMap n N H a κ b₀ μ) K)
      (runLane side₀ n N H a b M κ D p₀ b₀ m V₁) := by
  have f := y.toLayout.all_large.half_move side₀ (e:=true) v
  have z := (boundaries (N:=N) (H:=H) (a:=a) (b:=b) (b₀:=b₀) y.raw).partition
  have g := y.stage.partial_move (s:=side₀) (e:=true) f
  obtain ⟨_,u⟩ := j.permit
  have h := u.partial_move (s:=side₀) (e:=true) g
  rw [Road.pieces (μ:=μ) y,lane_mul,lane_mul]
  rw [z.compressed y.raw,← low_marked (D:=D) (N:=N) (H:=H) (a:=a) (b₀:=b₀) y.raw rfl μ]
  exact h

omit y
omit [NeZero n]
variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}



variable {Q₁ : ι → ℕ} {ν : ∀ i, Fin (n₀ i) → Prop}

theorem paid_lane (s : Bool) (δ₀ : 0 < δ)
    (v : ∀ i, Qualified (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (u : ∀ i, Tidy.Order (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (Q₁ i) (a₀ i)
      (f i) (p i) (l₀ i) (ν i) (m₀ i))
    (V : ι → Grid F) (b : Budget S)
    (s₁ : ∀ i, Slice.price δ (N₀ i) (H₀ i) (M₀ i) ≤ S i)
    (s₂ : ∀ i, Tidy.bill δ (N₀ i) (H₀ i) (M₀ i) (Q₁ i) ≤ S i) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,m₀ i)) (fun i => runLane s (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (m₀ i) (V i)) S := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
    (V i),k₀ i,m₀ i)
  have x : Paid F A A S := Paid.input
  have y := (Fixed.bit (F:=F) true).paid A b
  have z := (x.fst.pair y).seq
    ((paid_alternate s δ₀ (fun i => (v i).exact) V (fun _ => true)).mono s₁)
  have w := ((x.fst.fst.pair z).pair (x.snd.fst.pair y)).seq
    ((paid_shellLine s δ₀ v _ (fun _ => true)).mono s₁)
  have g := x.fst.fst.fst
  have r := g.fst.pair (g.snd.fst.pair (g.snd.snd.fst.pair
    (x.snd.fst.pair g.snd.snd.snd.snd)))
  exact (((r.pair x.fst.fst.snd).pair w).pair (x.snd.snd.pair y)).seq
    ((paid_flagLine s δ₀ u _ (fun _ => true)).mono s₂)
end NR15.Root.Road
