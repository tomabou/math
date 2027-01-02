import NR15.Line.Prepare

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

def pos (v : Sensor F X) (J : Zone D₀ X) (s : Front.State F X) (idx : Index F)
    (x d : Film F) (k : ℕ) := Scan.first v (Back.sample J.cfg s idx x d k)

def ticks (J : Zone D₀ X) (k l : ℕ) := (k-l+1)/J.cfg.amt+1

theorem ticks_fee (J : Zone D₀ X) (v : l ≤ k) :
    ticks J k l * M.scale + l ≤ k+2*M.scale := by
  have a := Nat.div_mul_le_self (k-l+1) M.scale
  have h : 0 < M.scale := M.valid
  rw [ticks,J.scale,add_mul];omega

def go (J : Zone D₀ X) (s : Front.State F X) (r : Index F) (d : Film F) (j : ℕ)
    (l : List (Job F)) :=
  if active r j then testPair (anchor r j) d :: l
  else stepJob s (J.cfg.initial j) (J.cfg.old j) d :: bindAt (J.cfg.old j) d :: l

namespace Trip

variable (tr : Trip J g box s₀ f₀ f₁ a b i k w₀ root L)
include tr

theorem lastStep (h₀ : Lab J g chan box tariff) (e : pos sens J s₀ w₀.row f₀ f₁ k = 0)
    (deck : Deck F) (l : List (Job F)) :
    March sens J tariff chan box deck w₀ (stepJob s₀ k f₀ f₁ :: l) w₀
      (testPair (J.cfg.target f₀) f₁ :: l) (ticks J k 0) := by
  have t := tr.survey h₀.mat
  have v : Scan.charge sens (Back.sample J.cfg s₀ w₀.row f₀ f₁ k) = k-0+1 := by
    rw [Scan.charge,t.size];unfold pos at e;rw [e]
  refine Runs.internal (i:=(k-0+1)/J.cfg.amt) ?_ h₀.port.laws
  change plan (w₀.state J deck) ((Front.dsu s₀,k),f₀,f₁)
    (Scan.search sens (Back.sample J.cfg s₀ w₀.row f₀ f₁ k)) _
      (Scan.charge sens (Back.sample J.cfg s₀ w₀.row f₀ f₁ k) / J.cfg.amt) = _
  unfold pos at e
  rw [v,Scan.search,e];rfl

theorem nextStep (h₀ : Lab J g chan box tariff) (e : pos sens J s₀ w₀.row f₀ f₁ k = m+1)
    (t : (g.panel i).2 m = j) (deck : Deck F) (l : List (Job F)) :
    ∃ r, March sens J tariff chan box deck w₀ (stepJob s₀ k f₀ f₁ :: l) (w₀.change r)
      (go J s₀ w₀.row f₁ (chief s₀ j)
        (back F :: back F :: stepJob s₀ m f₀ f₁ :: l)) (ticks J k (m+1)+1) ∧
      At J g box root (L ++ [Atlas.take F j] ++ [pairAct F j]) (w₀.change r) := by
  have y := tr.survey h₀.mat
  unfold pos at e
  let q := Back.sample J.cfg s₀ w₀.row f₀ f₁ k
  have v : Scan.charge sens q = k-(m+1)+1 := by
    rw [Scan.charge,y.size,e]
  have a : Scan.search sens q = (m+1,j,chief s₀ j) := by
    rw [Scan.search,e,Scan.peek,Nat.add_sub_cancel,Scan.addr,y.span,t]
    unfold Scan.lead Scan.height
    rw [show (Scan.config q).tall = Front.depth s₀ from h₀.mat.shape.depth tr.sync.fit]
    rfl
  obtain ⟨r,c,d⟩ := (h₀.port.passive tr.atPoint.ok).insert tr.atPoint.desk (Atlas.take F j)
  let lst := go J s₀ w₀.row f₁ (chief s₀ j) (back F :: back F :: stepJob s₀ m f₀ f₁ :: l)
  have b : March sens J tariff chan box deck w₀ (stepJob s₀ k f₀ f₁ :: l) (w₀.change r)
      (post (WP.push (pairAct F j)) :: lst) (ticks J k (m+1)) := by
    refine Runs.emit (i:=(k-(m+1)+1)/J.cfg.amt) (j:=0) ?_ rfl c
    change plan (w₀.state J deck) ((Front.dsu s₀,k),f₀,f₁) (Scan.search sens q) _
       (Scan.charge sens q / J.cfg.amt) = _
    rw [a,v]
    unfold plan lst go
    dsimp only
    split_ifs <;> first | rfl | contradiction
  obtain ⟨u,w,z⟩ := h₀.postStep (tr.atPoint.output d) (pairAct F j) deck lst
  exact ⟨u,b.chain w h₀.port.laws,z⟩
end Trip

end Line
end NR15.WP
