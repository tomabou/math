import NR53.InitLabPeriodCap
import NR53.InitLabPeriodCompressed
import NR53.InitLabPeriodTrail
import NR53.InitLabPeriodWave
import NR53.InitLabPeriodMultiple
import NR53.InitLabPeriodTall
import NR53.PinQueueRunCost
import NR53.InitLabPeriodShipping

/-! Every saved route through the directory bounds the number of paid levels of the live stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Phys Phys.Reader Phys.Reader.Collect Phys.Roll Wedge Wedge.Spin Wedge.Spin.Fold
open Front
open scoped Classical
variable {F : Type} [Field F] {n H D d : ℕ} {z : Layer F}
  {b : Bands.Stamp n} {i : Fin n} {γ : Fin n → Bool} {lit : Mem Bool}
  {stack₀ stack₁ : List (Bands.Stamp n)}
  {xs ys : List (Slip F (Fin n))} {κ τ : Replace.Packet F} {L : Set (Fin n)}
open Matrix Skew
variable [DecidableEq F] {S : Set (Fin n)} {j k : Fin n} {t : ℕ}
  {T : Fin n → FamilyOut F (Fin n)} {B B' : Plate F n}
  {a : Fin n → Fin n} {s p π : Fin n → ℤ} {u g : Fin n → Pile F}
  {P : FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F}
variable {c : Stock F} {m : ℕ} {t₁ : Palette n m}

theorem Trail.positive (q : Trail c t₁ γ s π H D p u j L)
    (a : RealPins c t₁) (d : CorrectDepth u L) : PositivePins c u j L := by
  intro i v f
  cases q with
  | ordinary _ b _ g =>
    cases g with
    | flat h _ z =>
      obtain ⟨k,id,l,r,_⟩ := b
      rw [savedName,ite_eq_left ((d _ h).head.mp (z _ h)).symm,Fin.val_inj] at l
      rw [bottomFlag,savedName,ite_eq_left ((d _ v).head.mp (z _ v)).symm,l] at f
      exact (a _ _ r f).elim
    | high _ _ _ _ _ pts => exact pts.exists_at _ v
  | compressed g =>
    obtain ⟨_,_,w⟩ := g.full
    exact Nat.zero_lt_one.trans_eq (w _ v).height.symm
  | archived g =>
    by_contra! w
    rw [bottomFlag,savedName,ite_eq_left (Nat.eq_zero_of_le_zero w).symm] at f
    exact g.real f
  | opened _ _ g _ => exact g.points.exists_at i v

theorem Trail.cap (q : Trail c t₁ γ s π H D p u j L)
    (a : RealPins c t₁) (d : CorrectDepth u L) (y : EncodedBy c u j L g) :
    Cap γ (H+2) D g L := by
  induction q generalizing g with
  | @ordinary D p u j L P h =>
    obtain ⟨i,k,e⟩ := h
    have w : Bands.rows γ L ⊆ {i,k} := by
      intro z h
      simpa using e _ (Bands.in_rows.mp h).1
    have q := card_le_card w
    have h := card_insert_le i ({k} : Finset (Fin _))
    rw [card_singleton] at h
    exact .small (by omega)
  | compressed h =>
    apply Cap.flat
    intro i m
    rw [← (y i m).height,(virtual_flag h m).2]
    rfl
  | archived h =>
    have b := h.localBound
    exact .small (by omega)
  | opened _ _ u lower ih =>
    obtain ⟨e,_⟩ := compress_points u.inside u.points
      (fun i m => (lower i m).positive a (d.lower u.points u.inside m)) y
    refine .high e (compressed_inside u.inside) ?_
    intro i m
    exact ih i m (d.lower u.points u.inside m) (compressed_children u.inside m)

end

/-! The same stack appearing in the paid wave has the local path bound certified by the directory. -/
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open Branched.UpperFile
variable {board : Flip.Board F} {flags : WaveFlags} {α₀ : ℕ}

theorem Stock.ReadyOn.stature
    (g : c.ReadyOn x₀ t₁ γ R S₀ H d)
    (r : Physical w c (Wedge.home R) (Front.paint n x₀.1.1) (Stock.axisPrice n x₀)
      (Stock.scope R S₀) Q t₁ C D₀.B f x₀)
    (z : Stacked R x₀ pieces) :
    Stature n γ (H+2) d (extract (Roll.layer (c.strip x₀))) := by
  refine collect_caps (T:=fun i => Recover.forget (Q i))
    (Stock.strip_depth r.width r.depth) r.alive r.unused r.board.fixed
    (Stock.roll_shows c z) (fun k h => (r.sketch h).shelf r.cast.real) ?_
  intro j e
  have h := g (R.ofAxis j) e.1
  rw [show R.hub (R.ofAxis j) = j from e.2] at h
  rw [← Phys.Reader.segment R e.2] at h
  exact h.cap r.cast.real (fun i _ => r.depth i) (r.encodes e)

theorem stature_wave {b₀ : Reduce.Peel.State F}
    (b : Flip.Encodes board C γ)
    (v : Stature n γ H d (extract z))
    (y : Reduce.Peel.Trace n (extract z) b₀.1) :
    Stature n (Bands.colors n (waveAt n board b₀ flags).board.2.1) H d
      (waveAt n board b₀ flags).job.1 := by
  change Stature n (Bands.colors n board.2.1) H d (boundPacket n b₀.1)
  rw [show Bands.colors n board.2.1 = γ from funext b.color]
  exact (v.normalized y).bounded

end

/-! A capped counter can overflow only at a large interval containing the axis. -/
section
open Finset Phys Phys.Reader Phys.Reader.Collect Phys.Roll Wedge Wedge.Spin Wedge.Spin.Fold
open Front
open scoped Classical
variable {F : Type} [Field F] {n H D d : ℕ} {z : Layer F}
  {b : Bands.Stamp n} {i : Fin n} {γ : Fin n → Bool} {lit : Mem Bool}
  {stack₀ stack₁ : List (Bands.Stamp n)}
  {xs ys : List (Slip F (Fin n))} {κ τ : Replace.Packet F} {L : Set (Fin n)}

section
open Collect.Traffic

def ceilingAt (lit : Mem Bool) (H : ℕ) (z : Layer F) (i : Fin n) :=
  min (credit lit z i) (2*H+2)

def toll (γ : Fin n → Bool) (H : ℕ) (b : Bands.Stamp n) (i : Fin n) : ℕ :=
  if tallAt γ H i b then 1 else 0

theorem capped (g : Rapid.Good n z) (a : pending z = true)
    (m : b.1 = group n z (pivot z)) (j : b.2.val = pivot z)
    (u : Route n d (Splitter.descend z) stack₀)
    (f : Bands.Ribbon (Bands.colors n lit) L (b::stack₀)) (i : Fin n) :
    ceilingAt lit H (Splitter.descend z) i + ceilingAt lit H (tail z) i + Traffic.lost n z i ≤
      ceilingAt lit H z i + extra b i + toll (Bands.colors n lit) H b i := by
  by_cases r : i ∈ b.1
  · have p := hit g a m j u f r
    have h := (show i ∈ group n z (pivot z) by rwa [← m]).2
    have t : i.val ∉ Splitter.live n (tail z) := by simp [Splitter.tail_live g,h]
    rw [show ceilingAt lit H (tail z) i = 0 by rw [ceilingAt,credit,ite_eq_right t];simp,
      add_zero]
    unfold ceilingAt toll
    by_cases v : H < (Bands.rows (Bands.colors n lit) b.1).card
    · rw [ite_eq_left (show tallAt (Bands.colors n lit) H i b = true from decide_eq_true ⟨r,v⟩)]
      have l : Traffic.lost n z i ≤ 1 := by unfold Traffic.lost;split <;> omega
      omega
    have t₀ : credit lit z i ≤ 2*H+2 := by
      rw [at_stamp r m j lit,grade]
      split_ifs <;> omega
    omega
  have p := Traffic.point g a m j u f i
  have q : Traffic.lost n z i = 0 := by
    unfold Traffic.lost
    apply ite_eq_right
    exact fun y => r (by rw [m];exact (focus_eq g i).mpr (Splitter.leaves.mp y).2.1)
  have e : i.val ∉ Splitter.live n (Splitter.descend z) := fun y =>
    r (by rw [m];exact (focus_eq g i).mpr (Splitter.from_band g y))
  have h : credit lit (Splitter.descend z) i = 0 := by rw [credit,ite_eq_right e]
  unfold ceilingAt
  omega

end

/-! The capped account sums over the two disjoint parts of the physical reader. -/
section
open Collect.Traffic Splitter

def ledger (lit : Mem Bool) (H : ℕ) (z : Layer F) (n : ℕ) :=
  ∑ i : Fin n, ceilingAt lit H z i

def visits (γ : Fin n → Bool) (H : ℕ) (xs : List (Bands.Stamp n)) :=
  ∑ i : Fin n, (xs.filter (tallAt γ H i)).length

theorem visits_step :
    visits γ H (stack₁ ++ b::stack₀) =
      visits γ H stack₀ + visits γ H stack₁ + ∑ i : Fin n, toll γ H b i := by
  unfold visits
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i h
  simp only [List.filter_append,List.length_append,List.filter_cons,toll]
  split <;> simp <;> omega

theorem account (u : Route n d z stack₀) (g : Rapid.Good n z)
    (f : Bands.Ribbon (Bands.colors n lit) L stack₀) (H : ℕ) :
    Splitter.changes n d z ≤ ledger lit H z n + 2*stack₀.length + visits (Bands.colors n lit) H stack₀ := by
  induction u with
  | nil a => simp [Splitter.changes,a]
  | @node z e b xs ys a m j u v x y =>
    have r := f.sub (List.sublist_append_right ys (b::xs))
    have p := Finset.sum_le_sum (s:=univ) fun i _ => capped (H:=H) g a m j u r i
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,spent] at p
    have h := small b
    have w := x (g.saves a).1.inside (r.sub (List.sublist_cons_self ..))
    have t := y (g.opened a).2.1 (f.sub (List.sublist_append_left ..))
    rw [Splitter.changes,ite_eq_left a,List.length_append,List.length_cons,visits_step]
    unfold ledger at *
    omega

end

/-! Bounding the number of classified departures requires only the local row bound and the overhead above it. -/
section
open Collect.Traffic

theorem event_bound (g : Rapid.Good n z)
    (h : Branched.Organized (Bands.colors n lit) (Collect.extract z))
    (r : Stature n (Bands.colors n lit) H D (Collect.extract z)) :
    Splitter.eventCount z ≤ n*(2*H+2) + 2*(Rapid.extract z).1 + n*D := by
  obtain ⟨L,vs,u,f⟩ := h
  obtain ⟨_,ws,v,t⟩ := emitted g (Nat.lt_succ_self _) g.size
    (t:=Collect.start z) (vs:=[]) ⟨rfl,trivial⟩
  rw [List.append_nil] at v
  change Reduce.Stack n (Rapid.extract z) ws at v
  have x := Reduce.stack u.2 u.1
  rw [← g.same,Splitter.already g] at x
  have e := Bands.same_shape x.2 v.2 (x.1.symm.trans v.1)
  have p := f.sub (Collect.Balance.subfold vs)
  have q := (r _ u).packed
  unfold TallBound at q
  rw [e] at p q
  have b₀ : ledger lit H z n ≤ n*(2*H+2) := by
    simpa only [ledger,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      (sum_le_sum (s:=univ) (fun i _ => show ceilingAt lit H z (i:Fin n) ≤ 2*H+2
        from min_le_right _ _))
  have b₁ : visits (Bands.colors n lit) H (ws.map Bands.stamp) ≤ n*D := by
    simpa only [visits,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      (sum_le_sum (s:=univ) (fun i _ => q i))
  have a := account t g p H
  rw [List.length_map,← v.1] at a
  rw [Splitter.eventCount,g.size]
  exact a.trans (Nat.add_le_add (Nat.add_le_add_right b₀ _) b₁)

end

end

/-! A single invoice covers the directional reader, the projection of pair changes and the row update. -/
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open Branched.UpperFile
variable {board : Flip.Board F} {flags : WaveFlags} {α₀ : ℕ}
open Repair Repair.Actual Phys.Reader.Collect.Splitter
variable {r₀ : ℕ} {y₀ : Departure F}

def readerUnits (N H d : ℕ) :=
  800*N*(d+1)*logFactor (200*N) + (N*(2*H+2+d))

def readBudget (N r H d : ℕ) : ℝ :=
  ((N:ℝ)+1)*(r+H+d+1)*((logFactor (200*N):ℝ)+1)^2

structure ReaderBound (n α H d N : ℕ) (z : Cabinet F) : Prop where
  source : Observed.Source n α z
  width : n ≤ N
  funds : Collect.funds n (Roll.layer z) ≤ 100*N*(d+1)
  log : logFactor (Roll.depth (Roll.layer z)) ≤ 8*logFactor (200*N)
  height : Stature n (rowBits n α) H d (extract (Roll.layer z))

namespace ReaderBound
variable (q : ReaderBound n α₀ H d N x₀)
include q

theorem records : (Rapid.extract (Roll.layer x₀)).1 ≤ 800*N*(d+1)*logFactor (200*N) := by
  have h := q.source.rapid.cost (Roll.depth (Roll.layer x₀)+1) (Collect.start (Roll.layer x₀))
  refine h.1.trans ((zero_add _).trans_le ((min_le_right _ _).trans ?_))
  exact (Nat.mul_le_mul q.funds q.log).trans_eq (by ring)

theorem packed : packedCount n x₀ ≤ readerUnits N H d := by
  unfold packedCount
  rw [show Actual.record (Uncut.thin x₀) = extract (Roll.layer x₀) from
    strip_extract (Roll.layer x₀),← q.source.rapid.same]
  exact (Reduce.count _ _).trans (q.records.trans (Nat.le_add_right _ _))

theorem events : eventCount (Roll.layer x₀) ≤ 2*readerUnits N H d := by
  have h := q.height
  have t := q.source.organized
  rw [← Retie.lit_bits] at h t
  have a := event_bound q.source.rapid t h
  have b := Nat.mul_le_mul_right (2*H+2+d) q.width
  have y := q.records
  unfold readerUnits
  rw [Nat.mul_add n (2*H+2) d] at b
  omega

end ReaderBound

end

end NR53.Branched.Rescan.Period
