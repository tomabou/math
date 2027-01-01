import FastLDMI.Dell.Serve

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Dell
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {o' : Event V K} {ζ : Option (Event V K)}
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
variable {w : Work V K} {seed : Store V K} {p₁ p₂ : Pulse (Family V K)}

variable [DecidableEq K]


abbrev work (kern : MM.Kernels) (v : Axis V) (M R : ℕ) (P Q : Input V K)
    (D : Finset V) (x : Store V K) :=
  serve kern v M R D P.mate P.pay Q.pay x

structure Collection (v : Axis V) (M R β : ℕ) (P Q : Input V K)
    (D : Finset V) (x : Store V K) (L : Matrix V V K) (G : Finset V) (X : Ink V K)
    (p : Pulse (Family V K)) (a : ℕ) : Prop where
  row : Row v M R (3*R) (Fir.tariff β R) P Q D univ x L G v.len X p a
  one : Singles P x G p.val.1

theorem extra_time (v : Axis V) (w : Work V K) (C : Finset V) (x : Store V K) (i : V)
    (p : Pulse (Family V K)) :
    let r := w (part C x.m i) i x.q (x.nodes i) p.val.2
    (Orchard.append v w C x i p).time+4 ≤ p.time + (r.time + 800*(v.len+1)) := by
  have := Small.Code.sub_le v C x.m i
  simp only [Orchard.append,Orchard.launch,bind_time,bind_val,ref_time,ref_val,Small.Code.sub_val,
    Pulse.read,Pulse.fst,Pulse.snd,Pulse.put,Pulse.join]
  omega

theorem push (b : Glen.Plan kern K v M β R) (g : Whole M R P Q D x L) (a : On P univ L X₀.1)
    (c : Collection v M R β P Q D x L G X₀ p₁ k)
    (h₀ : h ∈ sons univ x.m) (y : h ∉ G)
    (d : p₂.val = (Orchard.append v (work kern v M R P Q D x) univ x h p₁).val)
    (e : p₂.time ≤ (Orchard.append v (work kern v M R P Q D x) univ x h p₁).time+4) :
    Collection v M R β P Q D x L (insert h G) X₀ p₂ k := by
  obtain ⟨H,Y,Z,t,r⟩ := c.row.valid
  have o : On P (part univ x.m h) L p₁.val.2.1 :=
    On.sent (Harbor.child a g.forest.toSurface h) r t.confined (zone_disjoint y)
  obtain ⟨⟨N,H₁,f,s⟩,m,z⟩ := serve_ok b g h₀ (X₀:=p₁.val.2) o
  rw [Orchard.append_val] at d
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [d]
    exact ⟨_,_,_,t.add h₀ y f,r.trans (s.weaken (Glen.card_le v _))⟩
  · simp only [d,Orchard.add y,mul_add,work]
    have j := c.row.cost
    have n := e.trans (extra_time ..)
    unfold work at n
    omega
  rw [d]
  exact singles_add c.one m


end
end FastLDMI.Dell
