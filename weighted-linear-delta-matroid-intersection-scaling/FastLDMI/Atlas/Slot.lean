import FastLDMI.Atlas.Open

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N G H Z X Y : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
open Pulse Rise Crest
variable {R β c : ℕ} {v : Axis V} {T : MM.Seed} {r : List (Event V K)}
   {F : V → V → Pulse K} {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
   {x₀ y₀ : Matrix V V K × Matrix V V K}
   {l₀ : List (Current.Entry V K)} {fast : Bool} {J : Finset V}
variable [DecidableEq K]

variable {p₀ : Engine V K}


/-- The slot of a test is indexed by the size of its old region, minus one.
Tests along a strictly nested path thus use distinct rows. -/
def place (v : Axis V) (i : V) : ℕ := ((Rack.number v v.len v.indices.get).val i).val

theorem place_get (v : Axis V) (k : Fin v.len) : place v (v.indices.get k) = k.val := by
  rcases Rack.number_val v v.indices.get (v.indices.get k) with ⟨t,r,g⟩|⟨_,e⟩
  · have := v.nodup.get_inj_iff.mp g
    subst t
    exact congrArg Fin.val r
  exact (e k rfl).elim

theorem place_inj (v : Axis V) : Function.Injective (place v) := by
  intro i j
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (v.contains i)
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp (v.contains j)
  rw [place_get,place_get]
  exact fun e => congrArg _ (Fin.ext e)

def probe (v : Axis V) (C : Finset V) (h : V) :=
  if g : C.card-1 < v.len then v.indices.get ⟨C.card-1,g⟩ else h

theorem place_probe (v : Axis V) (n : C.Nonempty) (h : V) :
    place v (probe v C h) + 1 = C.card := by
  have p := card_pos.mpr n
  have s : C.card ≤ v.len := by rw [v.length_eq];exact card_le_univ _
  rw [probe,dif_pos (by omega),place_get];exact Nat.sub_add_cancel p

def size (v : Axis V) (C : Finset V) := countOn v C (fun _ => ref true)

theorem size_val (v : Axis V) (C : Finset V) : (size v C).val = C.card := by
  rw [size,countOn_val];simp

theorem size_le (v : Axis V) (C : Finset V) : (size v C).time ≤ 24*(v.len+1) := by
  unfold size
  exact (countOn_le v C (n:=1) fun _ => le_rfl).trans (by omega)

def key (v : Axis V) (C : Finset V) (h : V) := do
  let l ← size v C
  let t ← minus l 1
  let A ← vector v.indices
  let b ← Pulse.restrict v.len t
  Pulse.cases b (fun _ => ref h) (fun i => read A i)

theorem key_val (v : Axis V) (C : Finset V) (h : V) :
    (key v C h).val = probe v C h := by
  simp only [key,bind_val,size_val,vector_val,minus,restrict_val,probe]
  split <;> rfl

theorem key_le (v : Axis V) (C : Finset V) (h : V) :
    (key v C h).time ≤ 50*(v.len+1) := by
  simp only [key,bind_time,vector_time,minus,restrict_time,restrict_val]
  have t := size_le v C
  unfold Axis.len at *
  split <;> simp only [Pulse.cases,ref_time,Pulse.read] <;> omega


end
end FastLDMI.Atlas
