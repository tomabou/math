import FastLDMI.Vine.Last

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Vine
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}

open Amber
variable {level rate : ℕ}


open Orchard
variable {c₀ c₁ : ℕ} {Z₄ : V → Matrix V V K}

open Water River
variable {w : Work V K} {v₁ v₂ : Pulse (Family V K)} {r₀ : River.Page V K}
   {rs₀ : List (River.Page V K)} {X₄ X₅ X₆ : Ink V K}

variable [DecidableEq K] {d₁ d₂ : Pulse (Roll V K)}


local notation "o₀" => (stamp C h l f (Store.toBed x))
local notation "τ₀" => (Twig.fork l f (Store.toBed x) (Store.nodes x))
local notation "ζ₀" => (Amber.released M D C h q l f x)
local notation "child₀" => (part C (Store.m x) i)

theorem more (m : Control v M R level rate P Q D E j w) (seed : Store V K)
    (g : Frame M R P Q D E C h q L l f x B)
    (z₀ : Road M R P Q D E (part C x.m i) i x.q B (x.nodes i) r I t)
    (b : j ∈ I) (a : On P C L X₀.1)
    (p : Spring.Prepared v (I.card-1) (o₀::r) X₀ X₁)
    (ih : ∀ {X Y : Ink V K}, On P (part C x.m i) B X.1 → Spring.Prepared v (I.card-1) r X Y →
      Printed v M R level rate P Q D E j seed (part C x.m i) i x.q B (x.nodes i) r t X
        (write v w r (x.nodes i) Y)) :
    Printed v M R level rate P Q D E j seed C h q L τ₀ (o₀::r) (ζ₀+t) X₀
      (write v w (o₀::r) τ₀ X₁) := by
  have p₀ := Orchard.side_ok m.small (Orchard.inner m.next g a z₀ p)
  obtain ⟨H,Y,Z,d,u⟩ := p₀.valid
  have pa := Orchard.pass g a z₀ p d u
  obtain ⟨x₀,W,N,H₁,l₀,p',z,flow,fx,se,len,fee⟩ := ih pa.1 pa.2
  obtain ⟨d',u'⟩ := Orchard.finish g z₀ d fx se
  have kids := d'.children g.forest g.scope.raise
  have bs := z₀.last.2 b
  have base := m.ready g (Small.smaller _ _ _ bs)
  obtain ⟨y,N',H',l₁,p'',z',edge,done,sent,len',g₁,g₂⟩ :=
    Harbor.launch g.forest g.scope.raise g.branch d' (Harbor.link g.branch kids)
      base m.ground a g.big.size u' (Small.decrease g.branch i)
  obtain ⟨o',r',e,d₀,d₁⟩ := z₀.shape
  have step := write_more v w C h l f x X₁ (show r.head? = some o' by simp [e])
  dsimp only at step
  rw [d₀,d₁] at step
  refine ⟨y,_,N',H',l₀++l₁,p'+p'',z+z',?_,done,sent,?_,?_⟩
  · rw [step.1]
    exact flow.append (.one edge)
  · rw [List.length_append,Nat.cast_add,len,len',height_cons,add_comm]
    rfl
  have u₀ := flow.extend.2.1
  rw [card_empty,zero_add] at u₀
  have i₀ := z₀.base.big.member g.branch.low rfl
  have h₀ := Water.earlier g bs i₀ kids g₁ g₂ level (Amber.height r)
  have t := step.2 (u₀.trans (Glen.card_le v _))
  exact combine t p₀.cost fee h₀ o₀


end
end FastLDMI.Vine
