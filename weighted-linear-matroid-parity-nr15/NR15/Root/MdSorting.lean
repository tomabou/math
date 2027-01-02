import NR15.Root.MdPerch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Perch
open NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


open Handoff

theorem limit (κ : Replace.Packet F) (S : List (Fin n)) :
    Limited (orderTag n κ) .void S (κ.1:ℤ) := by
  intro cut _
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℤ)) ?_) ?_
  · intro j _
    rw [Height.tally]
    cases a : cut j <;> simp only [Height.meet] <;> split_ifs <;> omega
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  exact le_rfl

theorem Sound.series (v : Sound n d κ) :
    Shoal.charged (fresh κ) (fun _ : Fin n => True) =
      Spur.series (Reel.step n κ) κ.1 := by
  change Reel.marked (fresh κ) (fun _ : Fin n => True) 0 κ.1 = _
  unfold Reel.marked
  simp only [Nat.zero_add]
  refine (Filtered.same (B:=fun _ => True) (fun k e =>
    iff_of_true ⟨_,(v.recode.proper e).pivot,trivial⟩ trivial)).trans ?_
  exact Hull.match_series (fun _ e => step_eq e)

def cap (H M : ℕ) (κ : Replace.Packet F) (q : ℕ) :=
  M*(packet M κ q).1/H + 1

def batch (n d H M : ℕ) (κ : Replace.Packet F) (q : ℕ) (e : Bool) :=
  Spur.response n d H (packet M κ q) (fun _ => true) e

def evaluate (n d H M : ℕ) (κ : Replace.Packet F) (e : Bool) (X : Grid F × Grid F) :=
  scan X (fun t => batch n d H M κ (Height.pos e M t) e) M

namespace Tree
variable (v₀ : Tree n d N H M κ)
include v₀

theorem assembled :
    Spur.series (Reel.step n κ) κ.1 =
    Spur.series (fun q => Shoal.charged (packet M κ q) (fun _ : Fin n => True)) M := by
  unfold Spur.series
  rw [packets (g:=index M κ) (n:=M) (b:=fun k h _ => v₀.pos h)]
  · apply Hull.match_series
    intro q h
    have c := (v₀.toSound.trim (row M κ q)).series
    rw [packet,c,← word]
    exact Filtered.same (fun k e => by simpa only [true_and] using (v₀.index_iff e h).symm)
  intro i j a b _ _ e
  rcases v₀.ordered.monotone _ _ a b with w|w
  · have s := (v₀.proper (a.trans b)).pivot
    have u := v₀.toSound.before a b s (w s)
    have y : rank κ j/M ≤ rank κ i/M := Nat.div_le_div_right u.le
    unfold index at e
    omega
  exact (v₀.ordered.localAt _ (a.trans b)).comm (v₀.ordered.localAt _ b) w.symm

theorem small (q : ℕ) :
    ∀ i, #((range (packet M κ q).1).filter fun k =>
      Reel.flagged (packet M κ q) (fun _ : Fin n => True) k ∧
        i ∈ Old.area n (packet M κ q) k) ≤ M := by
  intro i
  refine le_trans (card_le_card ?_) (v₀.bound q i)
  intro k w
  obtain ⟨v,_,z⟩ := mem_filter.mp w
  have u := mem_range.mp v
  refine in_stack.mpr ⟨u,?_⟩
  change k < (skim κ (row M κ q)).1 at u
  rw [← area_eq u]
  exact z

theorem machine (q : ℕ) :
    Spur.Engine n d N H (packet M κ q).1 (packet M κ q) (fun _ => True) (fun _ => true) := by
  have a := skim_le κ (row M κ q)
  have v := v₀.toSound.trim (row M κ q)
  refine ⟨⟨v₀.positive,v₀.rows,v₀.rank,a.trans v₀.tall,v₀.cols,a.trans v₀.count⟩,?_,
    fun i => (v₀.small q i).trans v₀.short,v.recode.ordered,v.recode.proper,
    ⟨_,v.opened⟩,.void,univ.toList,?_,Perch.limit _ _⟩
  · simp
  simp

theorem routed (q : ℕ) :
    Scale.RoutePermit n d N H M (cap H M κ q) (packet M κ q) (fun _ => true) := by
  refine ⟨inferInstance,_,Scale.shortPlan (v₀.machine q) ?_ v₀.active v₀.short (v₀.small q)⟩
  rw [cap,Nat.mul_comm H]
  exact ((Nat.div_lt_iff_lt_mul v₀.positive).mp (Nat.lt_succ_self _)).le

theorem sent {e : Bool} {X : Grid F × Grid F} (w : Handoff.Twin d n K X) :
    Handoff.Twin d n (transport (drive e (Spur.series (Reel.step n κ) κ.1)) K)
      (evaluate n d H M κ e X) := by
  rw [v₀.assembled]
  exact Hull.drive_twin (V₀:=scan X (fun t => batch n d H M κ (Height.pos e M t) e))
    w (fun _ _ _ a => (v₀.machine _).apply e a)

theorem totals :
    ∑ q ∈ range M, (packet M κ q).1 ≤ κ.1 := by
  let pieces := fun q => (range κ.1).filter (fun i => row M κ q i)
  have b (q) : (packet M κ q).1 = (pieces q).card :=
    (Compact.built (row M κ q) κ.1).size
  have t : Set.PairwiseDisjoint (↑(range M)) pieces := by
    intro a x b y w
    refine disjoint_left.mpr ?_
    intro i u v
    obtain ⟨k,j⟩ := mem_filter.mp u
    exact w (((v₀.index_iff (mem_range.mp k) (mem_range.mp x)).mp j).symm.trans
      ((v₀.index_iff (mem_range.mp k) (mem_range.mp y)).mp (mem_filter.mp v).2))
  rw [sum_congr rfl (g:=fun i => (pieces i).card) (fun i _ => b i),← card_biUnion t]
  refine (card_le_card ?_).trans_eq (card_range κ.1)
  intro i g
  obtain ⟨_,_,w⟩ := mem_biUnion.mp g
  exact (mem_filter.mp w).1

theorem cap_sum : ∑ q ∈ range M, H*cap H M κ q ≤ M*(H*H+H) := by
  apply le_trans (sum_le_sum (g:=fun q => M*(packet M κ q).1+H) ?_)
  · rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.mul_add M]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left M (v₀.totals.trans v₀.tall)) _
  intro q _
  rw [cap,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

end Tree

end NR15.Root.Perch
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Perch
open NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


variable {L : ι → ℕ} {a₀ : ι → Replace.Packet F}
  {q₀ M₀ n₀ d₀ h₀ N₀ : ι → ℕ} {e : ι → Bool} {X : ι → Grid F × Grid F}

theorem pay_ranks (q : Budget S) (v : Budget (fun i => base (L i)))
    (l : ∀ i, (a₀ i).1 ≤ L i)
    (z : ∀ i, ((a₀ i).1:ℝ)*base (L i) ≤ S i) :
    Paid F a₀ (fun i => tab 0 (a₀ i).1 (rank (a₀ i))) S := by
  let n := fun i => (a₀ i).1
  refine Paid.tabulate (n:=n) (f:=fun i => rank (a₀ i)) q v 1
    (by simpa [n] using z) Paid.input.fst ((Fixed.num 0).paid a₀ q) ?_
  let J := fun i : Tick n => (a₀ i.1,i.2.val)
  have k : Fixed F (fun x : (Replace.Packet F × ℕ) × ℕ => up x.1.1 x.1.2 x.2) :=
    by circuit
  exact (Fixed.enumerate (n:=fun x : Replace.Packet F × ℕ => x.1.1)
    (by circuit) k J (fun i => v i.1) (fun i => base_nat (l i.1))).fst

theorem pay_fresh (q : Budget S)
    (l : ∀ i, (a₀ i).1 ≤ L i)
    (z : ∀ i, ((a₀ i).1:ℝ)*base (L i) ≤ S i) :
    Paid F a₀ (fun i => fresh (a₀ i)) S := by
  have r := pay_ranks q (fun _ => one_base _) l z
  let U := Replace.Packet F × Mem ℕ
  let x := fun i => (a₀ i,tab 0 (a₀ i).1 (rank (a₀ i)))
  have p : Fixed F (fun t : U => t.1.1) := by circuit
  have b : Fixed F (fun t : U × ℕ =>
      let a := t.1.1.2.1.2 t.2
      ((a.1,a.2.1,(t.1.2 t.2:ℤ),(1:ℤ),a.2.2.2.2) : Replace.Directive)) := by wireStep
  have h : Fixed F (fun _ : U => ((0,fun _ => 0,0,0,fun _ => false):Replace.Directive)) := by circuit
  have g := p.payTab h b x q (fun i =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_base _)).trans (z i))
  have a := (Paid.input.pair r).seq g
  have w := Paid.input (F:=F) (T:=S) (a:=a₀)
  refine (w.fst.pair ((w.snd.fst.fst.pair a).pair w.snd.snd)).congr ?_
  intro i
  simp only [x]
  unfold fresh
  congr 3
  funext j
  by_cases e : j < (a₀ i).1
  · rw [tab_in _ _ e,tab_in _ _ e,tab_in _ _ e]
    rfl
  rw [tab_out _ _ (le_of_not_gt e),tab_out _ _ (le_of_not_gt e)]

theorem pay_skim (a : ι → Replace.Packet F × Mem Bool) (h : Budget S)
    (d : ∀ i, ((a i).1.1:ℝ) ≤ S i) :
    Paid F a (fun i => skim (a i).1 (a i).2) S := by
  let X := Replace.Packet F × Mem Bool
  let m := fun i => enumerate (a i).2 (a i).1.1
  have f : Fixed F (fun x : X × ℕ => x.1.2 x.2) := by circuit
  have z : Paid F a m S := Fixed.enumerate (n:=fun x : X => x.1.1) (by circuit) f a h d
  apply (Paid.input.pair z).seq
  let c := fun i => (a i,m i)
  let Y := X × Ids
  have e : ∀ i, ((m i).1:ℝ) ≤ S i := fun i =>
    le_trans (Nat.cast_le.mpr (skim_le (a i).1 (a i).2)) (d i)
  have v : Fixed F (fun x : Y => x.2.1) := by circuit
  have p : Fixed F (fun x : Y => ((0,(fun _ => 0),0,0,fun _ => false) : Replace.Directive)) :=
    by circuit
  have k : Fixed F (fun x : Y × ℕ => x.1.1.1.2.1.2 (x.1.2.2 x.2)) := by circuit
  have u : Fixed F (fun x : Y => (fun _ => 0 : Mem F)) := by circuit
  have w : Fixed F (fun x : Y × ℕ => x.1.1.1.2.2 (x.1.2.2 x.2)) := by circuit
  have j : Paid F c c S := Paid.input
  exact j.snd.fst.pair ((j.fst.fst.snd.fst.fst.pair
    (v.payTab p k c h e)).pair (v.payTab u w c h e))

theorem skim_same {f g : Mem Bool} (h : ∀ j < κ.1, f j = g j) : skim κ f = skim κ g := by
  have e : enumerate f κ.1 = enumerate g κ.1 := by
    generalize κ.1 = n at *
    induction n with
    | zero => rfl
    | succ n ih =>
      change (if f n then pushId n (enumerate f n) else enumerate f n) =
        (if g n then pushId n (enumerate g n) else enumerate g n)
      rw [h _ (Nat.lt_succ_self _),ih (fun j v => h j (Nat.lt_succ_of_lt v))]
  unfold skim
  rw [e]

theorem pay_packet (q : Budget S)
    (l : ∀ i, (a₀ i).1 ≤ L i)
    (z : ∀ i, ((a₀ i).1:ℝ)*base (L i) ≤ S i) :
    Paid F (fun i => (a₀ i,M₀ i,q₀ i)) (fun i => packet (M₀ i) (a₀ i) (q₀ i)) S := by
  let X := (Replace.Packet F × ℕ × ℕ) × Mem ℕ
  let x := fun i => ((a₀ i,M₀ i,q₀ i),tab 0 (a₀ i).1 (rank (a₀ i)))
  have r := pay_ranks q (fun _ => one_base _) l z
  have a := Paid.input (F:=F) (T:=S) (a:=fun i => (a₀ i,M₀ i,q₀ i))
  have p : Fixed F (fun t : X => t.1.1.1) := by circuit
  have b : Fixed F (fun t : X × ℕ =>
      let u := t.1.1.2.1
      let v := t.1.1.2.2
      decide ((u-(v+1))*u ≤ t.1.2 t.2) && decide (t.1.2 t.2 < (u-v)*u)) := by circuit
  have y (i) : ((a₀ i).1:ℝ) ≤ S i :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_base _)).trans (z i)
  have g := p.payTab (.bit false) b x q y
  have s := (a.pair (a.fst.seq r)).seq g
  have t := (a.fst.pair s).seq (pay_skim _ q y)
  have k (i) := skim_le (a₀ i)
  have f := t.seq (pay_fresh (L:=L) q (fun i => (k i _).trans (l i))
    (fun i => le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (k i _))
      (zero_le_one.trans (one_base _))) (z i)))
  refine f.congr ?_
  intro i
  unfold packet
  apply congrArg fresh
  apply skim_same
  intro j e
  simp only [x,tab_in _ _ e,row]


end NR15.Root.Perch
