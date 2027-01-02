import NR15.Run.Gear

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S W U : Type} {B : ℕ} {K ρ : ℝ} {f : X → Bool} {idle : X} {nilY : Y}

namespace Gear
variable {g : Gear F S X Y} {b : Gear F W X Y} {c₀ : Gear F U X Y}
  {s u v : S} {i : ℕ} {r : Option X} {xs ys : List X}
  {e : Setting S X Y}

variable (h : g.Sound e f idle nilY n B K ρ)
include h

theorem Sound.compute (o : e.ok s) (x : X) :
    let a := (s,if g.need s then x else idle)
    Computed (g.cmd idle) e g.need ρ s x (g.update a).1.1 (g.update a).1.2
      (g.update a).2 (g.limit a+1) := by
  obtain ⟨v,k,y,t⟩ := h.valid s o (if g.need s then x else idle)
  exact ⟨le_add_of_nonneg_left (by positivity),⟨rfl,le_rfl⟩,v,k,y,t⟩

theorem Sound.engine : Engine (g.step e idle) (g.cmd idle) g.write g.need f idle nilY
    e n B K ρ := by
  refine ⟨h.pos,h.base,h.fee,h.low,h.none,h.cells,h.enough,h.first,
    fun s o x _ => ⟨_,_,_,_,h.compute o x⟩,fun _ v => v.1,?_,h.print⟩
  rintro s u r z j o ⟨eq,y,k,l⟩ x m _
  have t := h.compute o x
  dsimp only at t
  have r₀ : (if g.need s then x else idle) = r.getD idle := by
    cases r with
    | none => simp [eq]
    | some v => simp [eq,m _ rfl]
  rw [r₀,k] at t
  exact ⟨_,_,t,l⟩

omit h

structure Plug (g : Gear F S X Y) (b : Gear F W X Y) (a : S → W) : Prop where
  pull : ∀ s, b.need (a s) = g.need s
  fee : ∀ s x, b.limit (a s,x) = g.limit (s,x)
  rule : ∀ s x, b.update (a s,x) =
    ((a (g.update (s,x)).1.1,(g.update (s,x)).1.2),(g.update (s,x)).2)
  print : ∀ {n s d out t}, 1 ≤ t → g.write ((n,s),d) out t → b.write ((n,a s),d) out t

def enlarge (e : Setting S X Y) (a : S → W) : Setting W X Y :=
  ⟨fun w => ∃ s, e.ok s ∧ a s = w,e.price,e.good,e.label,e.cost,e.start,e.cap⟩

variable {a : S → W} (p : Plug g b a)
include p

theorem Plug.sound (h : g.Sound e f idle nilY n B K ρ) :
    b.Sound (enlarge e a) f idle nilY n B K ρ := by
  refine ⟨h.pos,h.base,h.fee,h.low,h.none,h.cells,h.enough,?_,?_,?_⟩
  · rintro z _ ⟨s,o,rfl⟩
    rw [p.pull];exact h.first z s o
  · rintro _ ⟨s,o,rfl⟩ x
    dsimp only
    rw [p.rule,p.pull,p.fee]
    have t := h.valid s o x
    exact ⟨⟨_,t.1,rfl⟩,t.2⟩
  rintro _ ⟨s,o,rfl⟩ l g₀ w t q
  obtain ⟨out,k,v⟩ := h.print s o l g₀ w t q
  exact ⟨_,k,fun d z => p.print (h.low.trans ((le_add_of_nonneg_right (show 0 ≤ load e.price l from List.sum_nonneg fun x hx => by obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx; exact h.cells y (g₀ _ m))).trans q)) (v d z)⟩

theorem Plug.step (h : g.step e idle s r x u i) :
    b.step (enlarge e a) idle (a s) r x (a u) i := by
  obtain ⟨o,y,k,m⟩ := h
  exact ⟨(p.pull s).trans o,y,by rw [p.rule,k],m⟩

theorem Plug.play (h : Play (g.step e idle) f s xs ys u i) :
    Play (b.step (enlarge e a) idle) f (a s) xs ys (a u) i := by
  induction h with
  | done => exact .done _
  | next v _ ih => exact .next (p.step v) ih
  | spin v _ ih => exact .spin (p.step v) ih

theorem Plug.trans {m : W → U} (v : Plug b c₀ m) : Plug g c₀ (m ∘ a) := by
  refine ⟨fun s => (v.pull _).trans (p.pull s),fun s x => (v.fee ..).trans (p.fee ..),
    fun s x => ?_,fun t q => v.print t (p.print t q)⟩
  simp [v.rule,p.rule]

end Gear
end Flow

end NR15.Run
