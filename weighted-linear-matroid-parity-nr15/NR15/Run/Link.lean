import NR15.Run.Terminal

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

/-- A sequential trace of an arbitrary tail of a pipeline.
Z may carry proof-only state alongside the concrete registers. -/
abbrev Port (Z X : Type) := Z → List X → Z → ℕ → Prop

structure Port.Laws (w : Port Z X) : Prop where
  nil : ∀ a, w a [] a 0
  add : ∀ {a b c xs ys j k}, w a xs b j → w b ys c k → w a (xs ++ ys) c (j+k)

def sink (p : Act S X) (f : X → Bool) : Port S X :=
  fun s xs v k => Play p f s xs [] v k

theorem sink_laws : (sink p₀ f).Laws :=
  ⟨Play.done,fun p z => Play.append p z⟩

variable {port : Port Z X} {r₀ r₁ r₂ : Z}

def Port.layer (w : Port Z X) (p : Act S X) (f : X → Bool) : Port (S × Z) X :=
  fun a xs b t =>
    ∃ ys i j, Play p f a.1 xs ys b.1 i ∧ w a.2 ys b.2 j ∧ t = i+j

theorem Port.Laws.layer (h : port.Laws) : (port.layer p₀ f).Laws := by
  refine ⟨fun a => ⟨_,_,_,.done _,h.nil _,rfl⟩,?_⟩
  rintro _ _ _ _ _ _ _ ⟨_,_,_,g,m,rfl⟩ ⟨_,_,_,o,r,rfl⟩
  exact ⟨_,_,_,g.append o,h.add m r,by omega⟩

theorem Port.Laws.head (h : port.Laws)
    (q : p₀ s (some x) z u j) (b : f z = false) :
    port.layer p₀ f (s,r₀) [x] (u,r₀) j := by
  exact ⟨_,_,_,.next q (.done _),by rw [keep,ite_eq_right (by simp [b])]; exact h.nil _,rfl⟩

theorem Port.Laws.silent (h : port.Laws)
    (q : p₀ s none z u j) (b : f z = false) :
    port.layer p₀ f (s,r₀) [] (u,r₀) (j+1) := by
  exact ⟨_,_,_,.spin q (.done _),by rw [keep,ite_eq_right (by simp [b])]; exact h.nil _,rfl⟩

theorem Port.emit (q : p₀ s none z u j) (b : f z = true) (e : port r₀ [z] r₁ i) :
    port.layer p₀ f (s,r₀) [] (u,r₁) (j+1+i) := by
  exact ⟨_,_,_,.spin q (.done _),by rw [keep,ite_eq_left b]; exact e,rfl⟩

theorem Port.pass (q : p₀ s (some x) z u j) (b : f z = true) (e : port r₀ [z] r₁ i) :
    port.layer p₀ f (s,r₀) [x] (u,r₁) (j+i) := by
  exact ⟨_,_,_,.next q (.done _),by rw [keep,ite_eq_left b]; exact e,rfl⟩

theorem Port.Laws.left (h : port.Laws) (q : port r₀ [] r₁ i) (m : port r₁ xs r₂ j) :
    port r₀ xs r₂ (i+j) := h.add q m

theorem Port.Laws.right (h : port.Laws) (q : port r₀ xs r₁ i) (m : port r₁ [] r₂ j) :
    port r₀ xs r₂ (i+j) := by simpa using h.add q m

end Flow

end NR15.Run
