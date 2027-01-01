import FastLDMI.River.Flow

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

variable {r r' : Page V K} {rs rs' rs₀ : List (Page V K)} {p₀ p₁ p₂ p₃ : ℕ} {z₀ z₁ z₂ : ℕ}
open Current


abbrev Runner (V K : Type) := Finset V → Store V K → Ink V K → List (Page V K) →
  Pulse (Result V K)

def boundary (C : Finset V) (rs : List (Page V K)) :=
  Pulse.inspect rs (fun _ => ref C) (fun r _ => ref r.previous)

theorem boundary_ok (s : Flow M a D E v μ J x X₀ rs C y X₁ l₀ p₀ z₀) :
    (boundary C rs).val = J ∧ (boundary C rs).time ≤ 5 := by
  cases rs with
  | nil => cases s
  | cons r t => exact ⟨s.head,le_rfl⟩

def paste (p q : Result V K) := do
  let l ← snd p
  let r ← snd q
  let y ← fst q
  let k ← chain l r
  Pulse.join y k

theorem paste_ok (p q : Result V K) : (paste p q).Ensures
    (fun t => t = (q.1,p.2++q.2)) (17+p.2.length*12) := by
  simp only [Ensures,paste,bind_val,bind_time,Pulse.fst,Pulse.snd,chain_val,Pulse.join]
  refine ⟨trivial,?_⟩
  have := chain_time p.2 q.2
  omega

def branch (T : MM.Seed) (v : Axis V) (E : Finset V) (M a : ℕ) (run : Runner V K)
    (C : Finset V) (x : Store V K) (X : Ink V K) (l r : List (Page V K)) := do
  let I ← boundary C r
  let z ← run I x X l
  let u ← fst z
  let q ← ref u.q
  let k ← snd z
  let Y ← Atlas.transfer T v E M a q k X I C
  let t ← run C u Y r
  paste z t

def bisect (T : MM.Seed) (v : Axis V) (E : Finset V) (M a : ℕ) (run : Runner V K) :
    Runner V K := fun C x X rs => do
  let p ← cut rs rs
  let l ← fst p
  let r ← snd p
  branch T v E M a run C x X l r

def divide (T : MM.Seed) (v : Axis V) (E : Finset V) (M a : ℕ) (μ : V → V) :
    ℕ → Runner V K
  | 0 => fun _ x X rs => do
    let _ ← ref false
    Pulse.inspect rs (fun _ => Pulse.join x []) (fun r _ => page v μ r x X)
  | d+1 => fun C x X rs => do
    let _ ← ref true
    let _ ← minus (d+1) 1
    Pulse.inspect rs (fun _ => Pulse.join x []) (fun r tail =>
      Pulse.inspect tail (fun _ => page v μ r x X) (fun _ _ =>
        bisect T v E M a (divide T v E M a μ d) C x X rs))

theorem divide_one {d : ℕ} (w : Edge M a D E v μ J x X₀ r C y X₁ l₀ p₀ z₀)
    (s : Rows v J C X₂ X₀) :
    (divide T v E M a μ d C x X₂ [r]).Ensures (fun t => t = (y,l₀)) (16+100000*p₀) := by
  have ⟨k,t⟩ := w.sound _ s
  cases d <;> simp only [Ensures,divide,bind_time,ref_time,bind_val,minus,inspect,k,true_and]
    <;> omega

theorem divide_pair {d : ℕ} (g : 1 < rs.length) {n : ℕ}
    (w : (bisect T v E M a (divide T v E M a μ d) C x X₂ rs).Ensures
      (fun t => t = (y,l₀)) n) :
    (divide T v E M a μ (d+1) C x X₂ rs).Ensures (fun t => t = (y,l₀)) (16+n) := by
  obtain _|⟨r,_|⟨q,t⟩⟩ := rs
  · contradiction
  · simp at g
  obtain ⟨e,v⟩ := w
  simp only [Ensures,divide,bind_time,ref_time,bind_val,minus,inspect,e,true_and]
  omega


end
end FastLDMI.River
