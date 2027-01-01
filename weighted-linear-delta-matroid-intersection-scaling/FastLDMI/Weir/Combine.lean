import FastLDMI.Weir.Series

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

variable {v₁ : Draw a (c*b'*(v₀.len+1)) o}

variable {room : Fintype.card U ≤ v₀.len}
    {pins : TJ.Sparse C.hub C.form s C.dummy C.mate}
    {wn : n' ≤ 10*(v₀.len+1)}

variable {D : Flag V K} {G : Method U V K} {P₀ : List (Site V K)}
    {b₀ n₀ : Site V K → ℕ}


include ch bh

theorem budget {m m' j k l x y : ℕ}
    (u : j ≤ 30) (i : k ≤ c*(b+x)*(N+1)) (v : l ≤ c*(b'+y)*(N+1))
    (d : m ≤ 15*c*(N+1)) (e : m' = x+y) :
    2+(2+(2+(j+1+(k+1+(l+1+m))))) ≤ c*(amount b b'+m')*(N+1) := by
  have y₁ : c ≤ c*b := by simpa using Nat.mul_le_mul_left c bh
  have y₂ := Nat.mul_le_mul_right N y₁
  subst m';unfold amount
  ring_nf at y₂ i v d ⊢;omega

omit bh
include room

theorem combine_ok (w : Bridge C s f A t (D A).val)
    (q : TJ.Sparse C.hub C.form s C.dummy C.mate)
    (m : (D A).time ≤ 30) (i : 1 ≤ b₀ A) (j : 1 ≤ n₀ A)
    (a : count n₀ P₀ ≤ 10*(v₀.len+1))
    (x : Provided C A (G A (D A).val) c (v₀.len+1) (b₀ A) (n₀ A))
    (y : Provided C (full t f p) (compile v₀ C.form D G P₀)
      c (v₀.len+1) (charge b₀ P₀) (count n₀ P₀)) :
    Provided C (full s f p) (compile v₀ C.form D G (A::P₀))
      c (v₀.len+1) (charge b₀ (A::P₀)) (count n₀ (A::P₀)) := by
  obtain ⟨L,h,g⟩ := x
  obtain ⟨M,k,r⟩ := y
  obtain ⟨v,y,t⟩ := w.joined (w₁:=h) (w₂:=k) (room:=room) (pins:=q)
    (ch:=ch) (bh:=i) (nh:=j) (wn:=a)
  simp only [Provided,compile,charge,count,Pulse.bind_val,Pulse.ref_val,
    Pulse.bind_time,Pulse.ref_time]
  exact ⟨_,y,budget (ch:=ch) (bh:=i) m g r t
    (w.length (a:=v) (h:=h.toCorrect) (k:=k.toCorrect))⟩


end
end FastLDMI.Weir
