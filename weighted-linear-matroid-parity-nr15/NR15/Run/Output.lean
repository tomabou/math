import NR15.Run.Link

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

variable {port : Port Z X} {r₀ r₁ r₂ : Z}
  {ans : Z → X → Prop}

def Solves (cmd : Command S X Y) (pr : Print S X Y) (need : S → Bool) (f tag : X → Bool)
    (blank : X) (nilY : Y) (K ρ : ℝ) (B : ℕ) (d : Mem S) (k n : ℕ)
    (w : Port Z X) (a : Z) (ans : Z → X → Prop) :=
  ∀ {xs z i j v m t}, Route cmd pr need f blank nilY K ρ B d k xs i →
    w a xs v j → ans v z → i+j ≤ m*B → 1 ≤ t → (n:ℝ) ≤ t →
    finalFee n (m+1) B K ρ ≤ t →
    Executes (delivery cmd pr need f nilY) tag ((B,n,m+1),starting d,blank) z t

theorem Solves.last (g : Engine p₀ cmd pr need f blank nilY env k B K ρ)
    (o : env.ok (d₀ k)) (b : ∀ x, f x = false → tag x = true) :
    Solves cmd pr need f tag blank nilY K ρ B d₀ k (k+1)
      (sink p₀ f) (d₀ k) (fun v z => p₀ v none z v 0 ∧ tag z = false) := by
  intro xs z i j v m t h a e
  exact h.terminal g o a e.1 b e.2

theorem Solves.prepend (u : Solves cmd pr need f tag blank nilY K ρ B d₀ (k+1) n port r₀ ans)
    (g : Engine p₀ cmd pr need f blank nilY env k B K ρ) (o : env.ok (d₀ k)) :
    Solves cmd pr need f tag blank nilY K ρ B d₀ k n
      (port.layer p₀ f) (d₀ k,r₀) (fun v z => ans v.2 z) := by
  rintro xs z i j v m t h ⟨_,_,_,p,w,rfl⟩ a e
  exact u (h.stage g o p) w a (by rwa [add_assoc])

variable {W : Type}
def Port.view (w : Port Z X) (h : W → Z) : Port W X := fun a xs b i => w (h a) xs (h b) i

theorem Port.Laws.view (u : port.Laws) (h : W → Z) : (port.view h).Laws :=
  ⟨fun _ => u.nil _,fun p q => u.add p q⟩

theorem Solves.view (u : Solves cmd pr need f tag blank nilY K ρ B d₀ k n port r₀ ans)
    (h : W → Z) (a : W) (v : h a = r₀) :
    Solves cmd pr need f tag blank nilY K ρ B d₀ k n (port.view h) a
      (fun y z => ans (h y) z) := by
  subst r₀
  intro xs z i j b m t r p
  exact u r p

theorem Solves.whole (u : Solves cmd pr need f tag blank nilY K ρ B d₀ 0 n port r₀ ans)
    (h : port r₀ [] r₁ j) (e : ans r₁ z) (b : j ≤ m*B) (o : 1 ≤ t) (g : (n:ℝ) ≤ t)
    (k : finalFee n (m+1) B K ρ ≤ t) :
    Executes (delivery cmd pr need f nilY) tag ((B,n,m+1),starting d₀,blank) z t :=
  u .empty h e (by simpa using b) o g k

end Flow

end NR15.Run
