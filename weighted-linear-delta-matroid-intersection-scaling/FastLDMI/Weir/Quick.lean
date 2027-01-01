import FastLDMI.Weir.Items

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


include w₁ w₂

theorem thin : (special (weave z a L M).entries).length ≤ c*amount b b' := by
  rw [whole,List.length_append,List.length_map]
  have := w₁.thin
  have := w₂.thin
  unfold amount;ring_nf;omega

include ch bh

theorem quick_ok (x : U → K) :
    let d := weave z a L M
    (quick z T W (C.lift x)).Ensures
      (fun z => z.1 = (special d.entries).map (act x) ∧
        ∀ w ∈ d.rods, z.2 w.key = d.cash x w.key) (c*amount b b') := by
  obtain ⟨⟨p,e⟩,t⟩ := w₁.quick x
  obtain ⟨⟨p',e'⟩,t'⟩ := w₂.quick x
  obtain ⟨r,v⟩ := plus_ok ((special L.entries).map (act x)) ((special M.entries).map (act x))
  simp only [Pulse.Ensures,quick,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,
    Pulse.fst,Pulse.snd,Pulse.join,Pulse.test_time,Pulse.test_val,p,p',cash,ite_self]
  refine ⟨⟨r,?_⟩,?_⟩
  · cases z with
    | false => exact e'
    | true => exact e
  have := w₁.thin
  have : 100 ≤ c*b := by simpa using Nat.mul_le_mul ch bh
  rw [List.length_map] at v
  unfold amount;ring_nf;omega


end
end FastLDMI.Weir
