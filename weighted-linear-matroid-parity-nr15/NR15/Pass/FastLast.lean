import NR15.Pass.Flash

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

namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem laterTrip (v : At J g box root W (w₀.change r₀))
    (x : active w₀.row i = false)
    (s : Pending J w₀.map (box.log w₀.base) f₁ b) (l : idOf f₁ ∈ g.domain)
    (z : Carries g f₂ i c) (t : Only R g.hue c (g.ink i)) (m : Short R c i)
    (y : Short R c g.hi) (u : Present R c) :
    Trip J g box s₀ f₂ f₁ c b i (g.weight i) (w₀.change r₀) root W :=
  ⟨v,e.sync,z,t,m,y,u,Back.Past.all _ _ _ _ _,le_rfl,s,l,e.pool i e.query.big le_rfl x,
    x,fun _ h _ r => e.pool _ h r.le⟩

theorem onlyLast (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = true) :
    Outcome J g box feed w₀ stack G₀ s₀ i j a root L result := by
  obtain ⟨b,xb,mb,hb,ab⟩ := e.minor y
  obtain ⟨r,t,u⟩ := e.insert h (e.last x y)
  have v := e.laterTrip u x xb.pending mb e.read.toCarries e.query.colored e.query.low
    e.query.top e.query.nonzero
  have price := report_kept (a:=a) xb x (le_refl (g.weight i)) e.mat
  have l := scale_fee J i
  rcases v.loop h.toLab (stack,1) [Back.back F] with ⟨w,n,run,pay⟩|⟨q,n,run,pay⟩
  · obtain ⟨r',last,rd⟩ := h.toLab.backStep pay.ready (stack,1) []
    have paid := (t.chain run h.port.laws).chain last h.port.laws
    have m : Motion J box w₀ (w.change r') i :=
      ((Motion.change w₀ r).chain pay.motion).chain (Motion.change w r')
    have b' := m.next.link hb
    refine .inl ⟨w.change r',_,h.emit paid,rd,m,pay.agree.as b'.symm,?_⟩
    intro o T f d s p
    have f' := m.next.trans f
    have b'' := p.alias (f.link b')
    obtain ⟨s',a'⟩ := pay.paid o T f d.bank d.safe b''.1
      (.inl fun _ => ⟨s,b''.2⟩) (xb.defer f' d.safe.1)
    refine ⟨s',?_⟩
    have h' := outstanding_mono (J:=J) (T:=T) m.retain
    rw [escrow_change,escrow,escrow,no_payback (Or.inr (m.retain _ y).1)]
    rw [purse_change] at a'
    dsimp only [Point.change,reportAt] at h' a' price ⊢
    simp only [dispatchCost,tickets,add_mul,one_mul];omega
  have s := h.early t run
  have z := s.lift (W:=L) (c:=a) (d:=g.val j)
    fun _ v => Hit.swap ((ab.next pay.next).restore (Hit.swap v))
  refine .inr ⟨q,_,z,pay.next,?_⟩
  intro o T k f d j₀ _ l' v₀ _ p
  have f' := pay.next.trans f
  have a' : M.prize T k a b := Award.swap (ab.prize (M:=M) (Award.swap p))
  have t := pay.paid o T k f d.bank d.safe l' v₀ a' (fun _ => j₀) (xb.defer f' d.safe.1)
  rw [purse_change] at t
  dsimp only [reportAt,Point.change] at price t
  simp only [add_mul,one_mul,escrow,dispatchCost,tickets];omega

end Issued
end Pass
end NR15.WP
