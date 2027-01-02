import NR15.Load.Printer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP

open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}

open Run.Flow 
open Root.Bands (Tiles count Box)
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
namespace Batch
variable {P₀ : Type} {B : ℕ} {m₀ : Msg F} {l₀ l₁ : List (Msg F)}
  {cfg : Params} {buf : Mem (Msg F)} {fuel : P₀}
  {ρ K ε W : ℝ} {dims : ℕ × ℕ × ℕ × ℕ}

variable {d : ℕ} {cost L₀ L₁ : I → ℝ} {work : I → Work P₀}
  {x₀ x₁ x₂ : I → ℝ} {driver : Driver P₀} {data₀ : I → Mem (Msg F)}

variable {input : I → X} {sl : Span}

variable {s₀ : Slip F P₀} {src : I → Slip F P₀}
  {fee x' y' z' : ℝ}


def pageGear (F : Type) [Field F] [DecidableEq F] : Gear F (Page F) (Msg F) (Msg F) :=
  ⟨fun _ => true,Fixed.bit true,fun a => receive a.1 a.2,fun _ => 0,
    Quick.fixed _ fixed_receive,echo _ _ (WP.blank F),bill_echo _ _ _ fixed_blank⟩

def pageSetting (F : Type) [Field F] (B : ℕ) : Setting (Page F) (Msg F) (Msg F) :=
  ⟨fun _ => True,fun _ => 0,fun _ => True,id,1,B,0⟩

theorem page_step (B : ℕ) :
    (pageGear F).step (pageSetting F B) (WP.blank F) = pageStep F := rfl

theorem page_sound (b : 0 < B) (q : 0 < n) (r : 0 ≤ ρ) (k : (B:ℝ)+B ≤ K) :
    (pageGear F).Sound (pageSetting F B) real (WP.blank F) (WP.blank F) n B K ρ := by
  have t : (1:ℝ) ≤ B := by exact_mod_cast b
  refine ⟨b,by linarith,r,t,⟨rfl,trivial,rfl,by simp [pageSetting]⟩,fun _ _ => le_rfl,
    by simpa [pageSetting],fun x => (q.ne' x).elim,?_,?_⟩
  · intro s _ x
    exact ⟨trivial,le_rfl,trivial,by simp [pageGear,receive,pageSetting,pull]⟩
  intro s _ l _ m a h
  have u : (B:ℝ) ≤ a := by simpa [pageSetting,load] using h
  exact display _ _ (t.trans u) u m

def waitMax (cfg : Params) := max (delay cfg true) (delay cfg false)
theorem wait_bound (cfg : Params) (β : Bool) : delay cfg β ≤ waitMax cfg :=
  by cases β <;> simp [waitMax]

namespace Kernel
variable (e : Kernel F P₀)

def gear (d : ℕ) (slack : 0 < ε) : Gear F (Marks (Driver P₀)) (Msg F) (Msg F) :=
  ⟨fun _ => true,Fixed.bit true,fun a => mark a.1 a.2,fun _ => 0,Quick.fixed _ fixed_mark,
    e.print d ε,e.issue d slack⟩

def setting (driver : Driver P₀) (cfg : Params) (fee ρ : ℝ) :
    Setting (Marks (Driver P₀)) (Msg F) (Msg F) :=
  ⟨fun x => x.1 = cfg ∧ x.2.1 = driver,rate cfg ρ,fun _ => True,
    render (e.loader driver cfg),1,fee,waitMax cfg⟩

theorem step (d : ℕ) (slack : 0 < ε) (fee ρ : ℝ) (driver : Driver P₀) (cfg : Params) :
    (e.gear d slack).step (e.setting driver cfg fee ρ) (WP.blank F) =
      markStep (P₀:=Driver P₀) (e.loader driver cfg) := rfl

theorem sound (p : Plan ε d B driver.1 cfg fee ρ)
    (b : 0 < B) (q : 0 < n) (k : (waitMax cfg:ℝ)*ρ + B + fee ≤ K) :
    (e.gear d p.slack).Sound (e.setting driver cfg fee ρ) real (WP.blank F) (WP.blank F)
      n B K ρ := by
  have y := p.positive
  have l := p.base
  have t : (1:ℝ) ≤ B := by exact_mod_cast b
  have v : rate cfg ρ (WP.blank F) = 0 := rfl
  refine ⟨b,by linarith [mul_nonneg (Nat.cast_nonneg (waitMax cfg)) y],y,t.trans l,
    ⟨rfl,trivial,rfl,by change 1 + rate cfg ρ (WP.blank F) ≤ 1;rw [v,add_zero]⟩,
    fun _ _ => rate_nonneg y _ _,by simpa [setting],fun x => (q.ne' x).elim,?_,?_⟩
  · rintro ⟨w,a,m⟩ ⟨rfl,rfl⟩ x
    dsimp only [gear,setting,mark,pull]
    split
    · exact ⟨⟨rfl,rfl⟩,wait_bound _ _,trivial,by
        simp [rate,op,named,inkAt,heads]⟩
    split
    · exact ⟨⟨rfl,rfl⟩,Nat.zero_le _,trivial,by simp [rate,WP.blank,op,emptyInfo]⟩
    next h => exact ⟨⟨rfl,rfl⟩,Nat.zero_le _,trivial,by simp [rate,h]⟩
  rintro ⟨w,a,m⟩ ⟨rfl,rfl⟩ l _ u t h
  exact e.prints p u h m

end Kernel

end Batch
end NR15.WP
