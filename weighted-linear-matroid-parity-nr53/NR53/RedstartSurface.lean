import NR53.RedstartOrders
import NR53.InitLabPeriodDirectoryProgram
import NR53.PackSeal

/-! Build the recovery command from the physical cabinet. Both the equality table and the directory are computed using field, comparison and memory primitives. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
open Phys.Bands.Level
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}
variable {c : Stock F} {C₀ : ℕ}
variable {x : Cabinet F} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))} {Ω : Form F (Fin n → F)}
variable {M : ℕ}
open Packing
open Ordinary NR53.Interval
variable {b : Answer} {opt : ℕ × ℕ × Bool} {f : Mem ℕ}
  {g : Fin n → Prop} {u₀ : Fin n → Fin n} {k₀ : ℕ}
  {machine : Recovery.Extract.Machine F k₀ δ}

abbrev Launch (F : Type) := Input F × (ℕ × Answer × Mem ℕ) × (ℕ × ℕ × Bool)

def order (y : Launch F) := orders (y.1.1.1.1.1.2+y.1.1.1.1.1.1)
  y.1.1.1.bound y.1.1.2.1.1 (publish y.1).1 (publish y.1).2
    y.2.1.1 y.2.1.2.1 y.2.1.2.2 y.2.2

def prelim (y : Launch F) := account y.1 + aspect y.1.1.2.1.1.1.1

theorem pay_order (l : I → Launch F) (v : ∀ i, Valid (l i).1) :
    Paid F l (fun i => order (l i)) (fun i => prelim (l i)) := by
  have a (i) : 0 ≤ account (l i).1 := by
    unfold account WalkData.price
    positivity
  have b (i) : aspect (l i).1.1.2.1.1.1.1 ≤ prelim (l i) :=
    le_add_of_nonneg_left (a i)
  have h : Budget (fun i => prelim (l i)) := fun i => (aspect_bound _).trans (b i)
  have u := Paid.input (F:=F) (a:=l) (T:=fun i => prelim (l i))
  have j := u.fst.seq ((pay_directory _ v).mono (fun i =>
    le_add_of_nonneg_right (zero_le_one.trans (aspect_bound _))))
  have q := u.fst.fst.snd.fst.fst
  have e := q.seq ((Front.lit_cost _).mono b)
  have y := Fixed.var (F:=F) (X:=Launch F)
  have t := y.fst.fst.fst.fst.fst
  have f₀ := (y.fst.fst.fst.fst.snd.snd.pair (t.snd.inc t.fst)).paid l h
  exact e.pair ((f₀.pair (q.fst.snd.pair j)).pair u.snd)

/-! The program which reads the cabinet is uniform over the proof witnesses for the display. -/
def start (c : Stock F) (x : Cabinet F) (D r : ℕ) (b : Answer) (f : Mem ℕ)
    (opt : ℕ × ℕ × Bool) : Launch F := (((c,x),D),(r,b,f),opt)

theorem start_order (z : c.Present x R γ D m N) :
    order (start c x D r b f opt) = orders (m+n) c.bound x.1.1
      (c.directory x D).1 (c.directory x D).2 r b f opt := by
  unfold order start
  dsimp only
  rw [z.tags,z.size]
  rfl

def Assembly (a : Code F (Launch F) (Command F)) (C : ℕ) :=
  ∀ l : Launch F, Valid l.1 → (a.run l).1 = order l ∧ ((a.run l).2:ℝ) ≤ C * prelim l

theorem assembly (F : Type) [Field F] [DecidableEq F] :
    ∃ a : Code F (Launch F) (Command F), ∃ C, Assembly a C := by
  obtain ⟨a,C,u⟩ := pay_order (fun i : {i : Launch F // Valid i.1} => i.val)
    (fun i => i.property)
  exact ⟨a,C,fun l v => u ⟨l,v⟩⟩

/-! Count physical rows by the true side bit of the equality display. The grant need not be increased when singleton rows are present. -/
section
variable [Fintype U] {e : ↥(chosen r b.2) → Fin n}

def columns (n : ℕ) (x : Cabinet F) := Hubs.side (small n (litData x.1.1).1.2)

def rowCount (γ : Fin n → Bool) := (Bands.rows γ Set.univ).card

theorem color (n : ℕ) (x : Cabinet F) (i : Fin n) :
    Front.paint n x.1.1 i = Packing.sign (columns n x i) := rfl

theorem oddColor (n : ℕ) (x : Cabinet F) (i : Fin n) :
    Front.paint n x.1.1 i % 2 = 1 := by
  rw [color,Packing.sign]
  cases columns n x i <;> decide

theorem marks (n : ℕ) (x : Cabinet F) :
    (Packing.marked (base (recount n (litData x.1.1)))).card ≤ rowCount (columns n x) := by
  apply card_le_card
  intro i e
  have w := (mem_filter.mp e).2
  rw [Packing.role (x:=recount n (litData x.1.1)) i] at w
  exact in_rows.mpr ⟨Set.mem_univ _,w⟩

theorem rowCount_le (γ : Fin n → Bool) : rowCount γ ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem rowCount_pos (m : (chosen r b.2).Nonempty)
    (w : ∀ i, (e i).val < (litData x.1.1).1.2) :
    0 < rowCount (columns n x) := by
  obtain ⟨i,h⟩ := m
  apply Finset.card_pos.mpr
  exact ⟨e ⟨i,h⟩,in_rows.mpr ⟨Set.mem_univ _,decide_eq_true (small_mem.mpr (w _))⟩⟩

/-! A terminal equality instance with a nonempty residual set gives a legal, fully paid command using only the actual packed rows. -/
structure Entrance (R : Hubs D₀ G) (x : Cabinet F)
    (g : Fin n → Prop) (u₀ : Fin n → Fin n) (r : ℕ) (b : Answer)
    (e : ↥(chosen r b.2) → Fin n) (f : Mem ℕ) (opt : ℕ × ℕ × Bool) : Prop where
  display : EndGraph R (litData x.1.1) g u₀
  thin : sparse R (litData x.1.1)
  tips : Function.Injective R.tip
  gates : Function.Injective e
  cover : ∀ i, (∃ j, e j = i) ↔ ∃ j, g j ∧ u₀ j = i
  sides : ∀ i, (e i).val < (litData x.1.1).1.2
  saved : ∀ i, f i.val.val = (e i).val
  pos : (chosen r b.2).Nonempty
  cap : 5*(litData x.1.1).1.2 ≤ opt.1^12

theorem Entrance.legal (v : Entrance R x g u₀ r b e f opt)
    (z : c.Present x R γ D m N) :
    Extract.Allowed (dispatch (order (start c x D r b f opt))) (13*n) := by
  rw [start_order z]
  exact permitted (Y:=x.1.1) (s:=b) v.display v.thin v.tips v.gates v.cover v.sides
    v.saved v.pos v.cap

end

end NR53.Branched.Rescan.Period.Stock
