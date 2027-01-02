import NR53.WideLabCircuitCompute

/-! Disjointness bounds the sum of local widths even if many cuts have simultaneously accumulated their maximum number of active positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
variable {y₀ : Flank F} {u₀ : Refinement F} {Y₁ : J → Flank F}
  {a₀ : J → Refinement F} {δ : ℝ}

theorem local_bound {y : Leaf F} {w : Palette}
    (a : Shows y w L S p M Z) : y.1.1.width ≤ y.1.1.N := by
  have f : y.1.1.width = Fintype.card (↥S) := a.matrix.names.count
  have g : y.1.1.N = Fintype.card (↥L) := a.matrix.cells.count
  rw [f,g]
  exact Fintype.card_le_of_injective (fun i : ↥S => (⟨i.val,a.matrix.subset i.property⟩ : ↥L))
    (fun i j h => Subtype.ext (congrArg (fun x : ↥L => x.val) h))

theorem Refinement.total_cost (h : Stored u₀.1.desk.log e B D k)
    (a : k + 1 ≤ r) (b : u₀.1.list.1 ≤ r) (v : 0 < δ) :
    u₀.bills δ ≤ 4 * (r:ℝ)^(9/4+δ-1) * (2*n) := by
  let c := fun i => (u₀.job i).labor (9/4+δ)
  let t := fun g => (((u₀.1.desk.log.leaf (B.axis g).val).1.1.N:ℝ)+1)
  have eq : u₀.bills δ = ∑ g, c (B.axis g).val := by
    obtain ⟨j,y⟩ := h.roots
    rw [Refinement.bills,← Fin.sum_univ_eq_sum_range (fun i => c (u₀.cells.2 i)),
      ← Equiv.sum_comp j (fun g => c (B.axis g).val)]
    exact sum_congr rfl (fun i _ => congrArg c (y i).symm)
  have w : ∑ g, t g ≤ 2*(n:ℝ) := by
    unfold t
    exact_mod_cast h.volume
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by positivity))
  rw [mul_sum]
  refine sum_le_sum (fun g _ => Tile.plain_rate (by linarith) _
    ((Nat.succ_le_succ (h.span g)).trans a) b ?_)
  exact Nat.succ_le_succ (local_bound (h.localData g))

/-! The two contact markers surround the sparse congruence. -/
section

def middleBoard (d : Desk F) := (flank d (atop d)).ready.output
def frontBoard (d : Desk F) := (d.shift false (middleBoard d)).result

def beforeEntry (B : Base V n) (D : V → Act F n) (l : List V)
    (e : Fin m ↪ Fin n) (H : Form F (Fin m → F)) :=
  (marker B D false l).add ((middleStep D l).add (joined B D l e H))

theorem before_eq (B : Base V n) (D : V → Act F n) (l : List V)
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (e : Fin m ↪ Fin n) (H : Form F (Fin m → F)) :
    (firstStep U l).add (beforeEntry B D l e H) =
      contactForm B.sockets B U D l (Pad e H) := by
  rw [contactForm,stages,Circuit.Part.serial_add,Circuit.Part.serial_add,
    Circuit.Part.serial_add,Circuit.Part.serial_add]
  rfl

theorem CutList.full (q : CutList l₀) : l₀.toFinset = univ := by
  ext i
  simp [q.all]

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem first (q : CutList l₀) :
    Flip.Encodes (firstBoard d) (physical (upperMap B D l₀ e H))
      (stageColor d.screen B D) :=
  h₀.inserted true q.nodup q.full h₀.table.initial

theorem middle (q : CutList l₀) :
    Flip.Encodes (middleBoard d) (physical ((middleStep D l₀).add (joined B D l₀ e H)))
      (stageColor d.screen B D) :=
  finished (y₀:=flank d (atop d)) (launched d (h₀.screened q)) h₀ q

theorem front (q : CutList l₀) :
    Flip.Encodes (frontBoard d) (physical (beforeEntry B D l₀ e H)) (inputColor d.screen B D) :=
  h₀.inserted false q.nodup q.full (h₀.middle q)

end Closing

end

/-! Linear charge and rectangular multiplication within the common budget. -/
def headCost (δ : ℝ) (n r : ℕ) := wideTime (9/4+δ) r (span n+r)

theorem stage_le {s : ℕ} (e : 0 < δ) (d : s + 1 ≤ r) :
    stageBudget n s ≤ headCost δ n r := by
  have p : 0 < r := by omega
  have a : (span n:ℝ) + 1 ≤ ((span n+r:ℕ):ℝ) :=
    by exact_mod_cast (show span n + 1 ≤ span n + r by omega)
  have c : (s:ℝ) + 1 ≤ (r:ℝ) := by exact_mod_cast d
  rw [stageBudget,mul_comm]
  exact (mul_le_mul c a (by positivity) (by positivity)).trans (wide_cover p (by linarith))

theorem headCost_one (e : 0 < δ) (u : 0 < r) : 1 ≤ headCost δ n r :=
  (stageBudget.one n 0).trans (stage_le e u)

theorem headCost_width (e : 0 < δ) (u : 0 < r) : (span n:ℝ) ≤ headCost δ n r :=
  (stageBudget.lower n 0).trans (stage_le e u)

theorem tile_limit (δ : ℝ) (r n : ℕ) :
    4 * (r:ℝ)^(9/4+δ-1) * (2*n) ≤ 4 * headCost δ n r := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show 2*n ≤ span n+r by unfold span;omega)) (by positivity)

theorem Flank.rate_limit (u : 0 < δ) (b : y₀.source.1 = span n)
    (h : y₀.list.1+1 ≤ r) : y₀.rate δ ≤ headCost δ n r := by
  have q : y₀.depth ≤ r := h
  have p : y₀.width ≤ span n + r := by rw [width,b];exact Nat.add_le_add_left q _
  exact (WideChoice.increase (by linarith : 2 ≤ 9/4+δ) q p).trans (WideChoice.use_plain ..)

/-! The entry arrays, markers, and middle multiplication use one execution. -/
structure FeeBounds (d : Desk F) (δ T : ℝ) : Prop where
  one : 1 ≤ T
  out : d.screen.charge ≤ T
  first : d.bill true d.screen.outBoard ≤ 2*T
  print : printCost (firstBoard d) ≤ T
  flank : (flank d (atop d)).rate δ ≤ T
  all : (Ledger.flank d (atop d)).ready.bills δ ≤ 4*T
  matrix : ((Ledger.flank d (atop d)).list.1:ℝ) ≤ T ∧ ((atop d).1:ℝ) ≤ T ∧
    ((Ledger.flank d (atop d)).list.1:ℝ)*((atop d).1:ℝ) ≤ T
  last : d.bill false (middleBoard d) ≤ 2*T

theorem paid_flank (a : J → Desk F × Flip.Board F) (b : Budget T)
    (u : ∀ i, ((a i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => flank (a i).1 (a i).2) T := by
  let x := Fixed.var (F:=F) (X:=Desk F × Flip.Board F)
  let y := Fixed.var (F:=F) (X:=(Desk F × Flip.Board F) × ℕ)
  exact Paid.input.pair (x.snd.fst.enumerate (y.fst.snd.snd.fst.get y.snd) a b u)

theorem paid_atop (a : J → Desk F) (w : ∀ i, FeeBounds (a i) δ (T i)) :
    Paid F a (fun i => atop (a i)) T := by
  let x := Paid.input (F:=F) (a:=a) (T:=T)
  have q : Budget T := fun i => (w i).one
  have g : Paid F a (fun i => (a i).screen.outBoard) T :=
    ((Desk.fixed_screen Fixed.var).paid a q).seq
      ((Window.paid_board _).mono (fun i => (w i).out))
  have h : Paid F a (fun i => firstBoard (a i)) T :=
    (x.pair g).seq ((pay_insertion true _).grow 2
      (fun i => by simpa using (w i).first))
  exact ((x.pair h).pair h).seq ((pay_decorate false _).mono (fun i => (w i).print))

theorem paid_middle (a : J → Desk F) (u : 0 < δ) (w : ∀ i, FeeBounds (a i) δ (T i)) :
    Paid F a (fun i => middleBoard (a i)) T := by
  let x := Paid.input (F:=F) (a:=a) (T:=T)
  have q : Budget T := fun i => (w i).one
  have g := (x.pair (paid_atop a w)).seq (paid_flank _ q (fun i => (w i).matrix.2.1))
  have h := g.pair (g.seq ((Flank.paid_left _ u).mono (U:=T) (fun i => (w i).flank)))
  refine h.seq ((Refinement.paid_output _ u (T:=fun i => 4*T i) ?_ ?_ ?_).grow 4 ?_)
  · intro i; linarith [q i]
  · exact fun i => (w i).all
  · intro i
    obtain ⟨p,r,s⟩ := (w i).matrix
    have t : T i ≤ 4 * T i := by linarith [q i]
    exact ⟨p.trans t,r.trans t,s.trans t⟩
  intro i; simp

theorem paid_front (a : J → Desk F) (u : 0 < δ) (w : ∀ i, FeeBounds (a i) δ (T i)) :
    Paid F a (fun i => frontBoard (a i)) T :=
  (Paid.input.pair (paid_middle a u w)).seq ((pay_insertion false _).grow 2
    (fun i => by simpa using (w i).last))

/-! Two marker passes add at most four rows per hidden block. -/
section

theorem flank_size {s w z : ℕ} (a : s + 1 ≤ r) (u : 0 < δ)
    (b : w = span n) (c : z = s) :
    (z:ℝ) ≤ headCost δ n r ∧ (w:ℝ) ≤ headCost δ n r ∧
    (z:ℝ)*(w:ℝ) ≤ headCost δ n r := by
  subst w z
  have l : (s:ℝ) * ((span n:ℝ)+1) ≤ headCost δ n r :=
    (stageBudget.rows le_rfl n).trans (stage_le u a)
  exact ⟨(le_mul_of_one_le_right (by positivity) (by simp)).trans l,
    (stageBudget.lower n s).trans (stage_le u a),
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans l⟩

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem bill_eq (o : Bool) {b : Flip.Board F} {q : Fin (span n) → Bool}
    (v : Flip.Encodes b (physical M₀) q) :
    d.bill o b = (span n:ℝ) + stageBudget n (tally (adjusted B D o q)) := by
  have x : d.width = n := h₀.stored.link.size
  have t : (enumerate (d.shift o b).next b.1).1 = tally (adjusted B D o q) :=
    (h₀.wired o b).count v
  rw [v.size] at t
  simp only [Desk.bill,x,t,v.size,stageBudget]

theorem bounds (q : CutList l₀) :
    tally (stageColor d.screen B D) ≤ tally σ + 2*Fintype.card V ∧
    tally (inputColor d.screen B D) ≤ tally σ + 4*Fintype.card V := by
  have t := h₀.growth true q.nodup q.full (covering d.screen n)
  rw [h₀.table.cover_height] at t
  refine ⟨t, (h₀.growth false q.nodup q.full _).trans ?_⟩
  change tally (stageColor d.screen B D) ≤ _ at t
  omega

theorem fees (q : CutList l₀) (u : 0 < δ)
    (a : k+1 ≤ r) (b : tally σ + 4*Fintype.card V + 1 ≤ r) :
    FeeBounds d δ (headCost δ n r) := by
  obtain ⟨t,w⟩ := h₀.bounds q
  have h : tally (stageColor d.screen B D) + 1 ≤ r := by omega
  have c := h₀.screened q
  have p : 0 < r := by omega
  have l : (flank d (atop d)).list.1 = tally (stageColor d.screen B D) :=
    row_number c.size c.color
  have y : (flank d (atop d)).list.1 + 1 ≤ r := by rw [l];exact h
  refine ⟨headCost_one u p, ?_, ?_, ?_, Flank.rate_limit u c.size y, ?_,
    flank_size h u c.size l, ?_⟩
  · rw [h₀.table.charge_eq]
    exact stage_le u (by omega : tally σ + 1 ≤ r)
  · rw [h₀.bill_eq true h₀.table.initial,two_mul]
    exact add_le_add (headCost_width u p) (stage_le u h)
  · rw [print_cost (h₀.first q)]
    exact stage_le u h
  · exact (Refinement.total_cost (u₀ := (flank d (atop d)).ready) h₀.stored a (Nat.le_of_succ_le y) u).trans (tile_limit ..)
  · rw [h₀.bill_eq false (h₀.middle q),two_mul]
    exact add_le_add (headCost_width u p) (stage_le u (by omega : tally (inputColor d.screen B D)+1 ≤ r))

end Closing

end

end Ledger

end NR53.Wedge.Spin.Deferred
