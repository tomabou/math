import NR15.Init.Upper

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)


abbrev Widths := Bool → ℕ
variable {span cost₀ cost₁ : Widths}

def bonusAt (M : Model R V A) (span : Widths) (β : Bool) :=
  12*M.energy β + 3*(span β + M.scale)
def reserveAt (D : Level M) (j : ℕ) (span cost : Widths) (i : ℕ) :=
  514*(cost (M.ink i) + j*(1+M.scale)) +
    if i < D.cut then bonusAt M span (M.ink i) else 0
def basic (M : Model R V A) (T : Caps) :=
  (volume T (delayFee M.conf) + maxDelay M.conf)*M.scale
def fund (D : Level M) (j : ℕ) (span cost : Widths) (T : Caps) :=
  basic M T + j*(128*fixedCost M) + pool M T (reserveAt D j span cost)

structure Width (J : Zone D X) (span cost₀ cost₁ : Widths) : Prop where
  total : ∀ b, (side J.cfg.total b).1 ≤ span b
  tile : ∀ b, cost₀ b + (side J.cfg.tile b).1 ≤ cost₁ b

def levy (J : Zone D X) (i : ℕ) :=
  514*J.fee i + 12*privateFee J i + 3*within J (fun k => loadCost J k*M.scale) i

theorem levy_sum (J : Zone D X) (T : Caps) :
    overhead J T = 128*fixedCost M + pool M T (levy J) := by
  unfold levy
  rw [pool_add,pool_add,pool_mul,pool_mul,pool_mul]
  simp only [overhead,cards,deposits,loads,add_assoc]

theorem Width.point (a : Width J span cost₀ cost₁) (i j : ℕ) :
    reserveAt D j span cost₀ i + levy J i ≤ reserveAt J.top (j+1) span cost₁ i := by
  have t := a.tile (M.ink i)
  have y : loadCost J i*M.scale ≤ span (M.ink i) + M.scale := by
    rw [loadCost,Nat.succ_mul]
    exact Nat.add_le_add_right ((Nat.div_mul_le_self ..).trans (a.total _)) _
  unfold reserveAt levy privateFee within bonusAt Zone.fee Zone.on Level.fee
  rw [Nat.succ_mul j]
  have h := J.ordered
  by_cases u₀ : i < D.cut
  · simp only [ite_eq_left u₀,ite_eq_left (u₀.trans_le h),u₀.not_ge,false_and,ite_false]
    omega
  by_cases u₁ : i < J.top.cut
  · simp only [ite_eq_right u₀,u₁, show D.cut ≤ i from le_of_not_gt u₀,true_and,ite_true]
    omega
  simp only [ite_eq_right u₀,u₁,and_false,ite_false]
  omega

theorem Width.raise (a : Width J span cost₀ cost₁) (T : Caps) (j : ℕ) :
    fund D j span cost₀ T + overhead J T ≤ fund J.top (j+1) span cost₁ T := by
  have h := pool_mono (M:=M) (T:=T) fun i => a.point i j
  rw [pool_add] at h
  rw [levy_sum,fund,fund,Nat.succ_mul j]
  omega

theorem pool_bound (M : Model R V A) (T : Caps) (f : Widths) :
    pool M T (fun i => f (M.ink i)) ≤ volume T f := by
  have h (b : Bool) : ∑ i ∈ entitled M T M.tickets, (if M.ink i = b then f b else 0)
      ≤ (T b).card * f b := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    refine Nat.mul_le_mul_right _ (card_le_card ?_)
    intro i hi
    obtain ⟨t,e⟩ := mem_filter.mp hi
    exact e ▸ (show i ∈ T (M.ink i) from (mem_filter.mp t).2)
  refine le_trans ?_ (Nat.add_le_add (h false) (h true))
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by cases M.ink i <;> simp

end Wire
end NR15.WP
