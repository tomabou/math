import FastLDMI.Weir.Pull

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


include ch bh v₁

theorem matched {X Y : List (Stub U V)}
    (q : List.Forall₂ (Crag.Match (c*b*(v₀.len+1))) Z X)
    (u : List.Forall₂ (Crag.Match (c*b'*(v₀.len+1))) P Y) :
    List.Forall₂ (Crag.Match (c*amount b b'*(v₀.len+1)))
      (Z.map (extend a) ++ P) (Pulse.roll X (one v₀ o) Y Pulse.cons).val := by
  induction q with
  | nil =>
    exact u.imp fun _ _ w => ⟨w.1,w.2.mono (by unfold amount;gcongr;omega)⟩
  | cons y _ ih =>
    rw [Pulse.roll]
    exact .cons (Weir.mapped (v₁:=v₁) (ch:=ch) (bh:=bh) y) ih

include w₁ w₂

theorem items_ok :
    List.Forall₂ (Crag.Match (c*amount b b'*(v₀.len+1)))
      (weave z a L M).entries (items v₀ o T W).val :=
  matched (v₁:=v₁) (ch:=ch) (bh:=bh) w₁.matching w₂.matching

omit ch bh v₁ w₂ in
theorem items_le (e : Fintype.card U ≤ v₀.len) :
    (items v₀ o T W).time ≤ 32*(v₀.len+1) := by
  have u := ((w₁.matching.length_eq.symm.trans_le (Crag.length_le w₁.useful)).trans e)
  have v := Pulse.roll_le T.items (p:=one v₀ o) W.items Pulse.cons
    (n:=12) (m:=5) (fun _ => le_rfl) (fun _ _ => le_rfl)
  simp only [items,Pulse.bind_time,Pulse.ref_time,Pulse.ref_val]
  omega


end
end FastLDMI.Weir
