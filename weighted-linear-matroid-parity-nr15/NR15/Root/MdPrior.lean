import NR15.Root.MdFunding
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Rank
open NR53 NR53.Nested NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Postorder
open Matrix Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b a M t u k q r : ℕ} {A : Assay F} {c : Duo F}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ} {D : ℕ}
  {N₀ H₀ M₀ D₀ d₀ : ι → ℕ} {e : Fin n ↪ Fin d}


open Branched Branched.Reduce Palette Pack Split Split.Pages Split.Pages.LocalPath
open Contacts.Remap.Runs
variable {ρ : ℕ} {v : Raw} {lit p : Mem Bool} {s : Pack.Strip} {C : Call F}


open Replace.Partial NR53.Front Phys.Reader.Collect.Balance
variable {κ : Replace.Packet F} {g : Grid F} {x : Pack.Board} {r₀ : Mem (Pile F)}
local notation "pt" => Postorder.Split.cut


def compressed (x : Pack.Board) (g : Grid F) : Postorder.Job F :=
  archiveJob (packed x x.1.table g)

theorem shape_read (k : ℕ) (a : k < x.1.table.1) :
    (compressed x g).shape.pin k = x.1.key (tip x.1.table k) ∧
    (compressed x g).shape.mask k = x.1.mask (tip x.1.table k) := by
  simp only [compressed,archiveJob,packed,Postorder.Job.shape,Postorder.Job.flags,Postorder.Job.count,
    Nested.Grove.pin,Nested.Grove.mask,tab_in _ _ a];exact ⟨rfl,rfl⟩

theorem touches (a : k < x.1.table.1) (j : ℕ) :
    j ∈ (compressed x g).shape.area k ↔ j < x.span ∧ x.1.mask (tip x.1.table k) j = true := by
  rw [Nested.Grove.area,mem_filter,mem_range,(shape_read k a).2];rfl

theorem pin_valid (v : Pack.Checked x.span κ) (e : Pegged x.1 κ) (k : ℕ) (a : k < x.1.count) :
    x.1.key k < x.span ∧ x.1.mask k (x.1.key k) = true := by
  have u := a.trans_eq e.count
  obtain ⟨i,q,r⟩ := v.unit u
  rw [Pack.Strip.key,Pack.Strip.mask,e.flags,q]
  exact ⟨i.isLt,by_contradiction fun s => one_ne_zero (r.symm.trans (v.small u i s))⟩

theorem compressed_sound (w : Layers x.1 x.span lit) (v : Pack.Checked x.span κ) (e : Pegged x.1 κ) :
    (compressed x g).shape.Sound := by
  refine ⟨?_,?_⟩
  · intro k a
    rw [touches a,(shape_read k a).1]
    exact pin_valid v e _ (w.ranges.blocks.room a)
  intro k l u a
  have q : l < x.1.table.1 := a
  have t := u.trans_lt q
  apply or_iff_not_imp_right.mpr
  intro r
  obtain ⟨j,h,p⟩ := Finset.not_disjoint_iff.mp r
  rw [touches t] at h
  rw [touches q] at p
  have y : tip x.1.table k ≤ tip x.1.table l := by
    rcases u.eq_or_lt with f|f
    · rw [f]
    exact (w.ranges.blocks.ordered f q).le.trans (w.ranges.blocks.lower q)
  intro i z
  rw [touches t] at z
  exact (touches q _).mpr ⟨z.1,w.nest _ _ y (w.ranges.blocks.room q)
    _ h.1 h.2 p.2 _ z.1 z.2⟩

theorem compressed_ground (w : Layers x.1 x.span lit)
    (v : Pack.Checked x.span κ) (e : Pegged x.1 κ)
    (s : ∀ i < x.span, #(stack x.1 i) ≤ H) (m : Uses x.span κ r₀) :
    Grounded (compressed x (lowGrid x r₀ x.1.table)) H := by
  refine ⟨compressed_sound w v e,?_,?_⟩
  · intro i a
    refine le_trans ?_ (s _ a)
    apply card_le_card_of_injOn (tip x.1.table)
    · intro k h
      obtain ⟨q,r⟩ := mem_filter.mp h
      have t : k < x.1.table.1 := mem_range.mp q
      exact mem_filter.mpr ⟨mem_range.mpr (w.ranges.blocks.room t),(touches t i).mp r |>.2,tallies t⟩
    intro k j l h p
    have t : k < x.1.table.1 := mem_range.mp (mem_filter.mp j).1
    have y : l < x.1.table.1 := mem_range.mp (mem_filter.mp h).1
    rcases lt_trichotomy k l with f|f|f
    · exact ((lt_of_lt_of_le (w.ranges.blocks.ordered f y) (w.ranges.blocks.lower y)).ne p).elim
    · exact f
    exact ((lt_of_lt_of_le (w.ranges.blocks.ordered f t) (w.ranges.blocks.lower t)).ne p.symm).elim
  intro k u i a
  have t : k < x.1.table.1 := u
  change rectangle x.1.table.1 x.span (packed x x.1.table (lowGrid x r₀ x.1.table)).2.2 k i = 0
  by_cases p : i < x.span
  · have h := (pin_valid v e _ (w.ranges.blocks.room t)).2
    have q : ¬x.1.mask (tip x.1.table k) i = true := fun y => a ((touches t i).mpr ⟨p,y⟩)
    have y : i ≠ x.1.key (tip x.1.table k) := fun f => q (f.symm ▸ h)
    rw [rectangle_in _ t p]
    dsimp only [packed]
    rw [rectangle_in _ t p,ite_eq_right y]
    have y₀ : i ≠ (κ.2.1.2 (tip x.1.table k)).1 := by rw [← e.flags];exact y
    rw [lowGrid,w.ranges.probes (a₀:=x) e v m k t i p y₀]
    apply sum_eq_zero
    intro l r
    have z := Nat.le_of_lt_succ (mem_range.mp r)
    have b := (Nat.add_le_add_left z (pt x.1.table k)).trans_eq (end_eq w.ranges t)
    exact v.small (n:=x.span) (b.trans_lt ((w.ranges.blocks.room t).trans_eq e.count)) ⟨i,p⟩
      (fun h => q (w.ranges.grow _ t _ _ (Nat.le_add_right _ _) b le_rfl i p
        (by rw [Pack.Strip.mask,e.flags];exact h)))
  simp [rectangle,tab,t,p]

theorem paid_old (a : ι → Replace.Packet F) (h : Budget S) (d : ι → ℕ)
    (t : ∀ i, Grounded (archiveJob (a i)) (d i))
    (u : ∀ i, Replace.Partial.effort (archiveJob (a i)).shape (d i) ≤ S i) :
    Paid F a (fun i => Pack.answers (a i)) S := by
  refine Paid.test (p:=fun i => (a i).1 = 0) h
    ((Fixed.left.eq (.num 0)).paid a h) ?_ ?_
  · exact ((Fixed.lit (0:F)).empty.empty.paid (fun i : {i // (a i).1 = 0} => a i) (fun i => h i.val)).congr
      (fun i => by simp only [Pack.answers,ite_eq_left i.property])
  have p (i : {i // (a i).1 ≠ 0}) := Nat.pos_of_ne_zero i.property
  have z : Fixed F (fun x : Replace.Packet F => archiveJob x) := by unfold archiveJob;circuit
  have q := paid_previous (fun i : {i // (a i).1 ≠ 0} => archiveJob (a i))
    (fun i => d i) (fun i => t i) p
  exact ((z.paid _ (fun i : {i // (a i).1 ≠ 0} => h i)).seq
    (q.mono (fun i => u i))).congr (fun i => by rw [Pack.answers,ite_eq_right i.property];rfl)

structure Tariff (s : ℝ) (x : Pack.Board) (M H : ℕ) (S : ℝ) : Prop where
  size : fee x.1 ≤ S
  time : x.gridTime x.1.table ≤ S
  pos : 0 < x.span
  far : ¬2*(M*M) ≤ H → fare s x.span x.1.table.1 ≤ S
  near : Replace.Partial.effort (compressed x (0:Grid ℚ)).shape (64*H) ≤ S

theorem Tariff.area_le {α : ℝ} (h : Tariff α x M H δ) : area x.1.table.1 x.span ≤ δ := by
  apply le_trans _ h.time
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (Pack.Board.seek_pos _)) (by positivity)

def Shortened (x : Pack.Board) (M H : ℕ) (r₀ : Mem (Pile F)) :=
  2*(M*M) ≤ H → Grounded (compressed x (lowGrid x r₀ x.1.table)) (64*H)

variable {s₀ : ℝ}
theorem paid_adapt (P : ProductSpec F s₀ (fun n b => b ≤ n)) (hs : 2 < s₀)
    (a : ι → Pack.Board × Mem (Pile F))
    (g : ∀ i, Tariff s₀ (a i).1 (M₀ i) (H₀ i) (S i))
    (u : ∀ i, Shortened (a i).1 (M₀ i) (H₀ i) (a i).2)
    {L : ι → ℝ} (h : Budget L)
    (q : ∀ i j, j < (a i).1.span → (logFactor ((a i).2 j).2.1:ℝ) ≤ L i)
    (l : ∀ i, area (a i).1.1.table.1 (a i).1.span * L i ≤ S i) :
    Paid F (fun i => (a i,M₀ i,H₀ i)) (fun i => lowHistory (a i).1 (a i).2) S := by
  have t : Budget S := fun i => (area_budget ..).trans (g i).area_le
  have w := Paid.input (F:=F) (a:=a) (T:=S)
  have d := w.fst.fst.seq ((Pack.paid_table _).mono (fun i => (g i).size))
  have c := (w.fst.pair d).seq (paid_clocks _ t (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans ((unit_fee _).trans (g i).size))
    (fun i => (g i).time))
  have b := (c.pair w.fst.snd).seq ((Pack.paid_ages _).mono (fun i => by
    change area (a i).1.span (a i).1.1.table.1 ≤ _
    rw [area,mul_comm]
    exact (g i).area_le))
  have z := (w.snd.pair (w.fst.snd.pair (d.fst.pair b))).seq
    ((Pack.paid_probes _ h q).mono l)
  let C := fun i => packed (a i).1 (a i).1.1.table (lowGrid (a i).1 (a i).2 (a i).1.1.table)
  have p : Paid F a C S := (w.fst.pair (d.pair z)).seq (Pack.paid_packed _ t (fun i => (g i).area_le))
  let A := fun i => (a i,M₀ i,H₀ i)
  have k : Fixed F (fun x : (Pack.Board × Mem (Pile F)) × ℕ × ℕ => decide (2*(x.2.1*x.2.1) ≤ x.2.2)) := by circuit
  have y : Paid F A (fun i => Pack.answers (C i)) S := by
    refine Paid.test (p:=fun i => 2*(M₀ i*M₀ i) ≤ H₀ i) t (k.paid _ t) ?_ ?_
    · let J := {i // 2*(M₀ i*M₀ i) ≤ H₀ i}
      exact Paid.input.fst.seq ((p.pull (fun i : J => i.val)).seq
        (paid_old (fun i : J => C i) (fun i => t i) (fun i => 64*H₀ i)
          (fun i => u i i.property) (fun i => (g i).near)))
    let J := {i // ¬ 2*(M₀ i*M₀ i) ≤ H₀ i}
    exact Paid.input.fst.seq ((p.pull (fun i : J => i.val)).seq
      (Pack.paid_prior P hs (fun i : J => C i) (fun i => t i)
        (fun i _ => (g i).pos) (fun i _ => (g i).far i.property)))
  exact Paid.input.fst.fst.pair ((Paid.input.fst.seq d).pair y)

open Postorder.Split.Pages.Compressed
theorem paid_striped (a : ι → Postorder.Job F × Mem Bool × Ids × Ids)
    (h : Budget S) (l : ∀ i, ((a i).2.2.1.1:ℝ) ≤ S i)
    (g : ∀ i, indexFee ((a i).2.1,(a i).1) ≤ S i) :
    Paid F a (fun i => striped (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2) S := by
  let p := Paid.input (F:=F) (a:=a) (T:=S)
  have e := (p.snd.fst.pair p.fst).seq ((Compressed.paid_bits _).mono g)
  have z := p.fst.fst.fst
  exact (z.pair p.fst.fst.snd.fst.snd).pair (((z.pair (e.pair p.snd.snd.fst)).seq
    (paid_fences _ h l (fun i => (row_count_le ..).trans (g i)))).pair p.snd.snd.snd)

end NR15.Root.Rank
