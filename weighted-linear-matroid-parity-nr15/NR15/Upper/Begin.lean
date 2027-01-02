import NR15.Upper.Strategy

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


def Notice (J : Zone D₀ X) (g : Book R V A sens) (p : Atlas R V A)
    (i j : ℕ) (T : Caps) :=
  M.charged T j ∨ Grant J g p i (g.tag j) T

structure Begun (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (w : Point M Y) (st : Back.Context F) (G U : Finset ℕ)
    (s : Front.State F X) (i j : ℕ) (a : Col F) (f : Ref F) (k root : ℕ)
    (L : List (Action F)) (r : Measure.Answer F) (x : Film F)
    (l : List (Front.Job F)) (n : ℕ) : Prop extends
    Issued J g box w st U s i j a f k root L r x where
  sent : Active J sens box ρ feed w st G s (proc i j f k :: l) w st U s
    (Front.post (Front.branch s i j r) :: childJobs i j f r l) n
  price : ∀ T, Notice J g w.map i j T → n*M.scale + M.scale + reserveHot J T U ≤
    reserveHot J T G + labor g k r

theorem issue (h : Engine J g chan box tariff feed)
    (e : Entry J g box w₀ stack G₀ s₀ i j a ref₀ k root L) (m : Step g s₀ i j a ref₀ k result)
    (l₀ : List (Front.Job F)) (ρ₀ : Rate (Front.State F X)) :
    ∃ G f n, Begun J g box ρ₀ feed w₀ stack G₀ G s₀ i j a ref₀ k root L result f l₀ n := by
  obtain ⟨U,n,z,c,u⟩ := h.cache.notice h.mat m (panel J sens box w₀ stack 0) G₀
    (mask₀:=Notice J g w₀.map i j)
    (fun _ v a t => v.elim id fun g => Proofs.warm h.mat m rfl t a g)
  refine ⟨U,_,_,⟨{e with src := e.src.more c.1},h.mat,m,u,rfl⟩,
    Front.branch_step h.cache.laws m.eq m.limit z,?_⟩
  intro T v
  have a := c.2 T v
  rw [m.fit.rate,labor,h.mat.scale,add_mul];omega

theorem warm_fail (e : w₀.map.Next o) (f : Fund J g box w₀ o T)
    (p : Permission M o T i (g.tag j)) : Notice J g w₀.map i j T :=
  .inr (f.grant e p)

theorem warm_won (m : Match J g) (e : Sync g s₀ w₀.map) (x : Chief g s₀ j)
    (w : w₀.map.Next o) (f : Fund J g box w₀ o T) (v : M.prize T u a (g.val j))
    (l : Short R (g.val j) u) (s : Best R (Pair V A a (g.val j)) P) :
    M.charged T j :=
  fully_charged m f.cash x e.fit (victory f.bank w (e.named _ x.mem) (Award.swap v) l s.swap)

theorem labor_limit (m : Match J g) (e : Step g s₀ i j a ref₀ k result) :
    labor g k result ≤ k + 4*J.fee i := by
  have a := e.labor
  have b := e.load.1
  rw [←m.coin,Front.coin];omega

end Pass
end NR15.WP
