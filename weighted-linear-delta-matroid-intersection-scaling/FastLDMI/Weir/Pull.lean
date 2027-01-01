import FastLDMI.Weir.Payload

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Weir
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j : U} {x y : U → K} {g f : V → K} {v : V} {s t d a : Finset V}
    {A X Y : Site V K} {c N b n b' n' : ℕ} {z : Bool} {p : V}
    {C : Context U V K} {L M : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K} {T W : Folio U V K}
    {J : List U} {r : Record U K}

variable {w : Bridge C s f A t z} {j₀ : Tail C f A t a}
    {h : Correct C A L} {k : Correct C (full t f p) M}

variable {v₀ : Axis V} {o : Option (Pull V)} {w₁ : Carries C A L T c (v₀.len+1) b n}
  {w₂ : Carries C (full t f p) M W c (v₀.len+1) b' n'}
  {ch : 100 ≤ c} {bh : 1 ≤ b} {nh : 1 ≤ n}


def Draw (a : Finset V) (n : ℕ) : Option (Pull V) → Prop
  | .none => a = ∅
  | .some y => (y ()).Ensures (· = a) n

theorem expose (g : V → K)
    (m : Answer C (full t f p) g n o) :
    ∃ a, Ford.End C.star C.arms C.hub C.form t f g a ∧ Draw a n o := by
  cases o with
  | none => exact ⟨∅,.inl ⟨rfl,m⟩,rfl⟩
  | some y =>
    obtain ⟨k,h⟩ := m
    exact ⟨_,.inr k,rfl,h⟩

def amount (b b' : ℕ) := 100*b + b'

def queries (n n' : ℕ) := 2*n + n'

variable {v₁ : Draw a (c*b'*(v₀.len+1)) o}
include ch bh v₁

theorem paid (y : Pull V) (m : (y ()).time ≤ c*b*(v₀.len+1)) :
    (combine v₀ y o ()).val = (y ()).val ∪ a ∧
    (combine v₀ y o ()).time ≤ c*amount b b'*(v₀.len+1) := by
  have x : 100 ≤ c*b := by simpa using Nat.mul_le_mul ch bh
  have j := Nat.mul_le_mul_right v₀.len x
  cases o with
  | none =>
    change a = ∅ at v₁
    simp only [combine,Pulse.cases,Pulse.bind_val,Pulse.ref_val,Pulse.bind_time,Pulse.ref_time,
      v₁,union_empty,amount,true_and]
    ring_nf at j m ⊢;omega
  | some v =>
    obtain ⟨d,k⟩ := v₁
    change (v ()).val = a at d
    have u := Cove.merge_ok v₀ (y ()).val a
    simp only [combine,Pulse.cases,Pulse.bind_val,Pulse.bind_time,d,u.1,amount,true_and]
    have := u.2
    ring_nf at j m k ⊢;omega

theorem mapped {y : Stub U V} (r : Crag.Match (c*b*(v₀.len+1)) e y) :
    Crag.Match (c*amount b b'*(v₀.len+1)) (extend a e) (one v₀ o y).val := by
  obtain ⟨j,t⟩ := paid (v₁:=v₁) (ch:=ch) (bh:=bh) _ r.2.2
  exact ⟨r.1,j.trans (congrArg (· ∪ a) r.2.1),t⟩


end
end FastLDMI.Weir
