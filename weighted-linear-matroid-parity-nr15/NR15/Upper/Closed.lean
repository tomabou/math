import NR15.Upper.Call

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

open Line
namespace Pass
open Back (Film idOf ink key anchor active Carries ClearFilm Warm Settings Index Ready Shape reserve)
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Front.Job F)}
  {tariff : Rate (Back.State F X)}
variable {s₂ s₃ s₄ : Front.State F X} {result : Measure.Answer F}
  {ρ₀ : Rate (Front.State F X)} {m₀ m₁ : Msg F} {G₀ G₁ G₂ G₃ : Finset ℕ}
  {stack stack₁ stack₂ : Back.Context F} {u₃ : Y}
variable {via : CacheChan F Z} {z₀ z₁ z₂ : Z × Hub F}
  {mask₀ mask₁ : Caps → Prop} {seat : ℕ → Z × Hub F}
open Front (Book Fit Chief Query Step Sync Advance Order Tree Group Process Sent InClass
  minId upper lower standing childJobs trial jobs give refund ask proc connect repeatJob finish
  endCall nextCall labor allowance advanceSkip)
open Measure (row reverse trim secondVal)

variable {feed : Feed F X Z} {r₂ r₃ : Reply F}
  {fr : Back.Frame F} {b₀ b₁ b₂ : List (Back.Job F)}
  {e₀ e₁ e₂ : Back.State F X} {z₃ z₄ : StageB F X Z × Hub F}
variable {frames frames₁ frames₂ : List (Back.Frame F)}
  {l₃ l₄ : List (Front.Job F)}
variable {act₁ act₂ : Action F} {f₃ f₄ f₅ : Film F} {i₀ i₁ i₂ i₃ k₀ k₁ k₂ k₃ : ℕ}
open Measure (coeff split cut child left)
open Back (fed)
variable {fr₀ fr₁ : Back.Frame F}

variable {lim₀ lim₁ : ℕ} {st₀ : Back.Context F}
open Front (Direct Turn Protect remember)


structure Closed (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w t : Point M Y) (s : Front.State F X) (i j root : ℕ) (L : List (Action F)) : Prop where
  ready : At J g box root L t
  history : History J w.map t.map (box.log w.base) (box.log t.base)
  fresh : ∀ k, w.map.Fresh k → t.map.Fresh k
  row : t.row = w.row
  base : t.base = w.base
  tied : t.map.key (g.tag (upper s i j)) = t.map.key (g.tag (lower s i j))
  cheap : ∀ o T G, balance J g box o T t G ≤ balance J g box o T w G

theorem closeCall (h : Engine J g chan box tariff feed)
    (v : At J g box root (rememberTwo L s₀ i j) w₁) (e : Order g s₀ i j)
    (f : Sync g s₁ w₁.map)
    (z : w₁.map.Agrees (g.tag (lower s₀ i j)) (g.val (upper s₀ i j)))
    (stack : Back.Context F) (G : Finset ℕ) (ρ₀ : Rate (Front.State F X))
    (l : List (Front.Job F)) :
    ∃ t, Active J sens box ρ₀ feed w₁ stack G s₁ (askTail s₀ i j l)
      t stack G (finish s₀ s₁ i j) l 3 ∧
      Closed J g box w₁ t s₀ i j root L := by
  have a := f.named _ e.top.mem
  have b := g.live _ e.top.mem
  obtain ⟨q,r,w,y,c⟩ := (h.under (stack:=stack) (G₀:=G) v).combine v.desk
    M.dag (h.mat.number e.top.mem) (h.mat.number e.bot.mem) b a z
  obtain ⟨t,s⟩ := connected c a z b D₀.start
  let u : Point M Y := ⟨q,w₁.row,w₁.base,r⟩
  have m : History J w₁.map q (box.log w₁.base) (box.log w₁.base) := .only (t.up J.gap)
  have p : At J g box root (rememberTwo L s₀ i j) u :=
    ⟨h.port.later v.ok s,v.dir.advance m,y⟩
  have run : Active J sens box ρ₀ feed w₁ stack G s₁ (askTail s₀ i j l)
      u stack G (finish s₀ s₁ i j) (refund F :: refund F :: l) 1 := by
    refine Front.weld_step (k:=0) ?_
    rw [f.fit.key,f.fit.key];exact w
  obtain ⟨r',w',y'⟩ := h.removeBoth p stack G l (finish s₀ s₁ i j) ρ₀
  refine ⟨u.change r',run.chain w' h.cache.laws,y',m,fun _ => retained c (active_key a b) (active_key z b),rfl,rfl,c.2.1,?_⟩
  · intro o T H
    have x := h.port.cheaper v.ok s o T
    dsimp only [balance,escrow,purse,Point.change,u];omega

theorem Closed.shift (v : Closed J g box w₁ w₂ s₀ i j root L)
    (r : Shift J g box w₀ w₁ s₁ (upper s₀ i j)) (e : Order g s₀ i j)
    (f : Fit g s₁) : Shift J g box w₀ w₂ (finish s₀ s₁ i j) (upper s₀ i j) := by
  have x := Advance.link f e.top.mem e.bot.mem (Nat.lt_succ_self _) (Nat.lt_succ_of_lt e.start.lt)
  refine ⟨r.toHistory.trans v.history,?_,?_,?_,?_⟩
  · rw [v.row];exact r.retain
  · rw [v.row];exact r.high
  · intro k h n y s d
    rw [v.row] at y
    exact v.fresh _ (r.spareKeys k h n y s d)
  intro k h n y s d
  rw [v.row] at y
  exact v.fresh _ (r.free k (was x h) n y s d)

end Pass
end NR15.WP
