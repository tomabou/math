import FastLDMI.River.Rows

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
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
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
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
variable [DecidableEq K]


structure Page (V K : Type) where
  scope : Finset V
  previous : Finset V
  link : Option V
  children : Store V K
  side : V → Store V K
  root : V
  length : ℤ

abbrev Result (V K : Type) := Store V K × List (Current.Entry V K)

def attach (u : Option V) (F : V → Store V K) (x : Store V K) :=
  Pulse.cases u (fun _ => ref F) (fun i => put F i x)

def attachVal (u : Option V) (F : V → Store V K) (x : Store V K) :=
  match u with
  | none => F
  | some i => Function.update F i x

theorem attach_le (u : Option V) (F : V → Store V K) (x : Store V K) :
    (attach u F x).time ≤ 7 ∧ (attach u F x).val = attachVal u F x := by
  cases u <;> exact ⟨by simp [attach,Pulse.cases,Pulse.put],rfl⟩

def page (v : Axis V) (μ : V → V) (r : Page V K) (x : Store V K) (A : Ink V K) := do
  let C ← ref r.scope
  let J ← ref r.previous
  let t ← ref r.link
  let y ← ref r.children
  let F ← ref r.side
  let h ← ref r.root
  let l ← ref r.length
  let S ← attach t F x
  let G ← Pulse.fst A
  let R ← Pulse.snd A
  let k ← Atlas.key v C h
  let f ← read R k
  Brook.level v C J y S G h μ l f

def startTable (v : Axis V) (r : Page V K) (A : Ink V K) :=
  A.2 (probe v r.scope r.root)

theorem page_le (v : Axis V) (μ : V → V) (r : Page V K) (x : Store V K) (A : Ink V K) :
    let w := Brook.level v r.scope r.previous r.children (attachVal r.link r.side x)
      A.1 r.root μ r.length (startTable v r A)
    (page v μ r x A).val = w.val ∧ (page v μ r x A).time ≤ 100*(v.len+1)+w.time := by
  intro w
  obtain ⟨u,t⟩ := attach_le r.link r.side x
  have p := Atlas.key_le v r.scope r.root
  simp only [page,bind_time,bind_val,ref_time,ref_val,Pulse.fst,Pulse.snd,
      t,Atlas.key_val,Pulse.read]
  exact ⟨rfl,(show 2+(2+(2+(2+(2+(2+(2+((attach r.link r.side x).time+1+
    (3+(3+((Atlas.key v r.scope r.root).time+1+(4+w.time))))))))))) ≤ _ by omega)⟩


end
end FastLDMI.River
