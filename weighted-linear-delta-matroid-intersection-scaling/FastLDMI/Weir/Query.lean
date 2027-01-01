import FastLDMI.Weir.Quick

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


namespace Bridge
include w

theorem rest (v : ¬sees C.hub C.form A.zone A.normal g)
    (u : Answer C (full t f p) g (c*b'*(v₀.len+1)) o) :
    Answer C (full s f p) g (c*amount b b'*(v₀.len+1)) o := by
  cases o with
  | none => exact w.empty v u
  | some y =>
    obtain ⟨j,m⟩ := u
    exact ⟨w.before v j,m.trans (by unfold amount;gcongr;omega)⟩

include w₁ w₂ j₀ ch bh nh v₁

theorem query (d : TJ.blank (TJ.erased C.dummy C.mate s) g) :
    (raw v₀ o T W g).Ensures (Answer C (full s f p) g
      (c*amount b b'*(v₀.len+1))) (c*queries n n') := by
  obtain ⟨r,y⟩ := w₁.ask g (fun _ x => d _ (TJ.Loom.erased_mono w.head x))
  have j : 100 ≤ c*n := by simpa using Nat.mul_le_mul ch nh
  simp only [raw,Pulse.Ensures,Pulse.ref_time,Pulse.ref_val,Pulse.bind_val,Pulse.bind_time]
  generalize k : (T.raw g).val = Z at *
  cases Z with
  | none =>
    obtain ⟨d,u⟩ := w₂.ask g (fun _ x => d _ (TJ.Loom.erased_mono w.tail x))
    exact ⟨w.rest r d, by
      simp only [Pulse.cases,Pulse.bind_time,Pulse.ref_time,Pulse.ref_val,queries]
      ring_nf;omega⟩
  | some u =>
    obtain ⟨r,b⟩ := r
    obtain ⟨m,l⟩ := paid (v₁:=v₁) (ch:=ch) (bh:=bh) u b
    refine ⟨⟨?_,l⟩,?_⟩
    · change High C.star C.arms C.hub C.form s f g (combine v₀ u o ()).val
      rw [m]
      obtain ⟨_,_,d⟩ := w.trek
      exact w.winner (m₀:=w.crown) (w₀:=d) r j₀
    simp only [Pulse.cases,Pulse.bind_time,Pulse.ref_time,queries];ring_nf;omega
end Bridge


end
end FastLDMI.Weir
