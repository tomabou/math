import NR15.Line.Scan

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

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

namespace Trip

variable (tr : Trip J g box s₀ f₀ f₁ a b i k w₀ root L)
include tr

theorem invoice (m : Match J g) (v : Takes g a w₀.map f₁) (u : Init J w₀.map p i) :
    extraAt J box (w₀.reset p) (J.cfg.target f₀) f₁ =
      levelFee J (box.log w₀.base) i (idOf f₁) a := by
  rw [tr.fee v m,extraAt,tr.alphaId];rfl

theorem closed (h₀ : Lab J g chan box tariff)
    (v : Past g w₀.map f₁ i 0 a) (u : Init J w₀.map p i)
    (c : Compared J g box root L (J.cfg.target f₀) f₁ (cap g.lo a) b (w₀.reset p) w₁ n) :
    Returned J g box f₁ a b i k w₀ w₁ root L (ticks J k 0+n) := by
  have t := tr.done v
  have h := (u.go (box:=box)).chain (c.motion i)
  refine ⟨c.ready,c.saved, (v.later h.next).fail tr.pure tr.top c.agree,
    h,t.later h.next,?_,fun j v => (c.motion g.hi).high j v⟩
  intro o T w r y z x d
  have l := w.link c.tied
  obtain ⟨d₁,fee⟩ := c.paid o T w r y z (tr.grant h₀.mat x l) d
    (tr.reject h₀.mat t (h.next.trans w) r z x l)
  refine ⟨d₁,?_⟩
  have j := purse_init (o:=o) (T:=T) tr.atPoint h₀.port u
  have s := ticks_fee J (Nat.zero_le k)
  rw [tr.invoice h₀.mat t u] at fee
  rw [add_mul,reportAt];omega

theorem lastWin (h₀ : Lab J g chan box tariff)
    (v : Past g w₀.map f₁ i 0 a) (u : Init J w₀.map p i)
    (r : Reward J g box (J.cfg.target f₀) f₁ (cap g.lo a) b (w₀.reset p) q n)
    (hit : Strike sens J tariff chan box deck (w₀.reset p) l₀ q root L (cap g.lo a) b n)
    (proto : Signal J p (box.log w₀.base) (J.cfg.target f₀) f₁ (cap g.lo a) b) :
    Rewarded J g box f₁ a b i k w₀ q (ticks J k 0+n) := by
  have step := u.top.next.trans r.next
  refine ⟨step,?_⟩
  intro o T h w f y l _ award e d
  have t : Award R V A g.old g.color T h a b := by
    rw [h₀.mat.old,h₀.mat.col];exact award
  have x : Award R V A g.old g.color T h (cap g.lo a) b := v.award tr.pure tr.top tr.pending.agree tr.pending.live t
  rw [h₀.mat.old,h₀.mat.col] at x
  obtain ⟨P,g₁⟩ := hit.hit
  have h₁ := paid_win (J:=J) (f₀:=J.cfg.target f₀)
    (by rw [tr.alphaId];exact e) proto.source f
    ((proto.some g₁.live).agree.later (r.next.trans w)) (x.smaller l) g₁
  have fee := r.price o T w f y (.inl h₁) d (x.smaller l)
  have j := purse_init (o:=o) (T:=T) tr.atPoint h₀.port u
  have s := ticks_fee J (Nat.zero_le k)
  rw [tr.invoice h₀.mat (tr.done v) u] at fee
  have fj := frozen_le J T w₀.row i
  change n*M.scale + 30*M.scale + savings J T w₀.row ≤ _ at fee
  rw [add_mul,reportAt];omega

theorem close (h₀ : Lab J g chan box tariff) (e : pos sens J s₀ w₀.row f₀ f₁ k = 0)
    (deck : Deck F) (l : List (Job F)) :
    Route J g chan box tariff s₀ f₀ f₁ a b i k w₀ root L deck l := by
  have v := (tr.survey h₀.mat).scanned
  unfold pos at e; rw [e] at v
  obtain ⟨p,u,s⟩ := tr.prepare h₀.mat (tr.done v)
  have move : March sens J tariff chan box deck w₀ (stepJob s₀ k f₀ f₁ :: l) (w₀.reset p)
      (testPair (J.cfg.target f₀) f₁ :: l) (ticks J k 0) :=
    tr.lastStep h₀ e deck l
  rcases h₀.compare (tr.atPoint.reset h₀.port u) s
    (by rw [tr.alphaId];exact tr.actor.mem) tr.member deck l with ⟨w,n,t,r⟩|⟨q,n,z,r⟩
  · exact .inl ⟨w,_,move.chain t h₀.port.laws,tr.closed h₀ v u r⟩
  have next := u.top.next.trans r.next
  have t := (z.extend move h₀.port.laws).lift (W:=L) (a:=cap g.lo a) (c:=a) (d:=b)
    (fun _ h => (v.later next).win tr.pure tr.top (tr.pending.agree.later next) h)
  exact .inr ⟨q,_,t,tr.lastWin h₀ v u r z s⟩
end Trip

end Line
end NR15.WP
