import NR15.Run.Engine

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

variable {f : X → Bool} {need : S → Bool} {blank : X} {nilY : Y}

variable {p₀ : Act S X}

variable {cmd : Command S X Y} {env : Setting S X Y} {d₀ : Mem S}
  {tag : X → Bool}

variable (h : Engine p₀ cmd pr need f blank nilY env n B K ρ)
include h

theorem Engine.resting (o : env.ok s) (m : i+1 ≤ env.cap) (x : X) :
    Accept (delay cmd need f nilY) env.safe (env.meter ρ) n ρ
      (s,i+1) x (s,i) false nilY 1 := by
  refine ⟨le_rfl,⟨le_rfl,?_⟩,⟨o,by omega⟩,h.none.2.1,fun _ => rfl,?_⟩
  · simp [elapse,rest]
  simp [Setting.meter,pull]
  linarith only [h.none.2.2.2,h.fee]

theorem Engine.skipping (o : env.ok s) (x : X) (m : pass need f ((s,0),x) = true) :
    Accept (delay cmd need f nilY) env.safe (env.meter ρ) n ρ
      (s,0) x (s,0) true nilY 1 := by
  refine ⟨le_rfl,⟨le_rfl,?_⟩,⟨o,Nat.zero_le _⟩,h.none.2.1,?_,?_⟩
  · simp [elapse,m,passthrough]
  · intro e
    simp [pass,h.first e s o] at m
  simp [Setting.meter,pull]
  linarith only [h.none.2.2.2]

theorem Engine.processing (o : env.ok s) (m : pass need f ((s,0),x) ≠ true)
    (a : Computed cmd env need ρ s x u i y t) :
    Accept (delay cmd need f nilY) env.safe (env.meter ρ) n ρ
      (s,0) x (u,i) (need s) y t := by
  refine ⟨a.one,⟨a.one,?_⟩,⟨a.within,a.bound⟩,a.allowed,fun e => h.first e s o,?_⟩
  · simp only [elapse,Nat.lt_irrefl,decide_false,Bool.false_eq_true,m,↓reduceIte]
    exact ⟨_,a.step,rfl⟩
  simp only [Setting.meter,Nat.cast_zero]
  linarith only [a.cost]

theorem Engine.station : Station (Delayed p₀ f blank) (delay cmd need f nilY)
    (release pr) env.safe n B K ρ (env.meter ρ) env.label := by
  refine ⟨h.pos,h.base,h.fee,h.low,h.cells,?_,?_,?_,fun s m => h.print s.1 m.1⟩
  · intro a o
    have l : (a.2:ℝ) ≤ env.cap := by exact_mod_cast o.2
    exact ⟨mul_nonneg (sub_nonneg.mpr l) h.fee,by
      simp only [Setting.meter]
      linarith only [h.enough,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.2) h.fee]⟩
  · rintro ⟨s,_|i⟩ ⟨o,m⟩ x
    · by_cases z : pass need f ((s,0),x) = true
      · exact ⟨_,_,_,_,h.skipping o x z⟩
      obtain ⟨u,i,y,t,a⟩ := h.future s o x z
      exact ⟨_,_,_,_,h.processing o z a⟩
    exact ⟨_,_,_,_,h.resting o m x⟩
  intro a b r w o v t z
  cases v with
  | wait => exact ⟨_,_,h.resting o.1 o.2 t,h.none.2.2.1⟩
  | @hole s u i x y d g m =>
    obtain rfl := z i rfl
    exact ⟨_,_,h.skipping o.1 _ (by simp [pass,h.ready o.1 g,m]),h.none.2.2.1⟩
  | @exec s u r y d g m =>
    obtain ⟨v,b,w,e⟩ := h.trueStep o.1 g t z m
    have er := h.ready o.1 g
    have k : pass need f ((s,0),t) ≠ true := by
      cases r with
      | none => simp [pass,er]
      | some i => simp [pass,er,z i rfl,m i rfl]
    exact ⟨_,_,er ▸ h.processing o.1 k w,e⟩
end Flow

end NR15.Run
