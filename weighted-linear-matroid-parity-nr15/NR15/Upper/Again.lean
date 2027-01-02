import NR15.Upper.Found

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


def repeatCost (J : Zone D₀ X) (v : Index F) (i k : ℕ) :=
  carry J i k + 2*spare J v i + 2*M.scale

structure AgainLoss (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X)
    (i j : ℕ) (a : Col F) (k : ℕ)
    (t : Point M Y) (H : Finset ℕ) (v : Front.State F X)
    (root : ℕ) (L : List (Action F)) (n : ℕ) : Prop where
  ready : At J g box root L t
  sync : Sync g v t.map
  shift : Shift J g box w t v i
  agree : t.map.Agrees j a
  paid : ∀ o T z, t.map.Next o → Fund J g box w o T →
    M.charged T i → Permission M o T i j → j < z → Short R a z →
    box.Safe o T t.base ∧
      n*M.scale + purseAt J g box o T t H v z ≤
        purseAt J g box o T w G s z + repeatCost J w.row i k

structure AgainGain (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X)
    (i j : ℕ) (a : Col F) (k : ℕ)
    (q : Atlas R V A) (n : ℕ) : Prop where
  next : w.map.Next q
  paid : ∀ o T z u, q.Next o → Fund J g box w o T → M.charged T i →
    j < z → Short R a z → D₀.cut ≤ u → Short R a u → j ≤ u →
    M.prize T u a (A j) →
      n*M.scale ≤ purseAt J g box o T w G s z + repeatCost J w.row i k

def Again (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (w : Point M Y) (st : Back.Context F) (G : Finset ℕ)
    (s : Front.State F X) (i j : ℕ) (a : Col F) (f : Ref F) (k : ℕ)
    (v : Front.State F X) (root : ℕ) (L : List (Action F)) (l : List (Front.Job F)) :=
  (∃ t H n, Active J sens box ρ feed w st G s (repeatJob i j f k :: l) t st H v l n ∧
    AgainLoss J g box w G s i j a k t H v root L n) ∨
  (∃ q n, WinAt J sens box ρ feed w st G s (repeatJob i j f k :: l) q root L a (A j) n ∧
    AgainGain J g box w G s i j a k q n)

theorem callAgain (h : Engine J g chan box tariff feed)
    (t : Front.Tree g s₀ i (minId s₀ j) a ref₀ k s₁)
    (v : Strategy J g box ρ₀ feed s₀ i (minId s₀ j) a ref₀ k s₁)
    (e : Entry J g box w₀ (pack frames) G₀ s₀ i (minId s₀ j) a ref₀ k root L)
    (u : j ∈ g.zone) (l : List (Front.Job F)) :
    Again J g box ρ₀ feed w₀ (pack frames) G₀ s₀ i j a ref₀ k s₁ root L l := by
  obtain ⟨r,m,s⟩ := h.repeatStep e.atPoint i j ref₀ k (pack frames) G₀ l s₀ ρ₀
  have a' : Entry J g box (w₀.change r) (pack frames) G₀ s₀ i (minId s₀ j) a ref₀ k root
      (L ++ [remember s₀ j]) := ⟨s,e.sync,e.src,e.pool,e.query⟩
  have y := Book.index u
  have z := e.sync.fit.heads.low _ y
  have l' := (mem_pane.mp u).2.2
  have c : minId s₀ j < J.top.cut := h.mat.hi ▸ z.trans_lt l'
  have tag := (g.halt _ (g.window.sub u) l').1
  have val := (g.halt _ (g.window.sub u) l').2.2
  have ow := e.sync.equal _ y
  rw [tag] at ow
  rcases v a' (refund F :: l) with ⟨w,U,n,wrun,p⟩|⟨q,n,wrun,p⟩
  · obtain ⟨r',w',d⟩ := h.delete p.ready (pack frames) U l s₁ ρ₀
    have r₁ := p.shift.next.link ow
    refine .inl ⟨w.change r',_,_,(m.chain wrun h.cache.laws).chain w' h.cache.laws,
      d,p.sync t a'.sync,p.shift.before.after r',p.agree.as r₁,?_⟩
    intro o T z₀ f q₀ b l z' u'
    obtain ⟨d',e'⟩ := p.paid o T z₀ f (q₀.output r) b (l.alias (f.link r₁).symm) (z.trans_lt z') u'
    refine ⟨d',?_⟩
    rw [purseAt_change,localCost,ticket_right c,show (w₀.change r).row = w₀.row from rfl] at e'
    rw [purseAt_change,repeatCost,add_mul,add_mul,one_mul];omega
  have c' := (wrun.extend m h.cache.laws).lift (W:=L) (c:=a) (d:=A j) fun _ x => by
    rw [← val];exact Hit.swap (restoreOne (e.sync.later p.next) y (Hit.swap x))
  refine .inr ⟨q,_,c',p.next,?_⟩
  intro o T z₀ u f d b z' u' k' v' y' pr
  rw [← val] at pr
  have g' : M.prize T u a (g.val (minId s₀ j)) :=
    Award.swap (awardOne e.sync y (M:=M) (Award.swap pr))
  have x := p.paid o T z₀ u f (d.output r) b (z.trans_lt z') u' k' v'
    ((Book.small t.query.little.mem).up (z.trans y')) g'
  rw [purseAt_change,localCost,ticket_right c,show (w₀.change r).row = w₀.row from rfl] at x
  rw [repeatCost,add_mul,one_mul];omega

end Pass
end NR15.WP
