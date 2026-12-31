import Rank2.Internal.SpinAvoid

/-! Repeated avoidance with exclusions returns the required distinct
parameters. Output heights at every repetition come from the original
alphabet, independently of the polynomial evaluation algorithm. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Polynomial Surface

variable {m d h w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {r : Directory m} {u v t : K}
    {F : Avoid d m} {P : ℕ[X]} {c : Fin samples → K}
    {M : Surface m K} {l : List (Fin samples)}

structure Partial (M : Surface m K) (s : Fin 6 → Fin m) (u v : K)
    (c : Fin samples → K) (l : List (Fin samples)) : Prop where
  good : ∀ i ∈ l, Picked M s u v (c i)
  distinct : ∀ i ∈ l, ∀ j ∈ l, c i = c j → i = j

theorem Partial.add (hp : Partial M s u v c l) (ht : Picked M s u v t) (hn : ∀ i, t ≠ c i)
    (i : Fin samples) : Partial M s u v (Function.update c i t) (i::l) := by
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j; rwa [Function.update_self]
    rw [Function.update_of_ne h]
    exact hp.good j ((List.mem_cons.mp hj).resolve_left h)
  · intro j hj k hk he
    by_cases h : j = i
    · subst j
      rw [Function.update_self] at he
      by_contra hh
      rw [Function.update_of_ne (Ne.symm hh)] at he
      exact hn _ he
    by_cases h' : k = i
    · subst k
      rw [Function.update_self,Function.update_of_ne h] at he
      exact (hn _ he.symm).elim
    rw [Function.update_of_ne h,Function.update_of_ne h'] at he
    exact hp.distinct j ((List.mem_cons.mp hj).resolve_left h)
      k ((List.mem_cons.mp hk).resolve_left h') he

def insert (d m : ℕ) (i : Fin samples) : Code (Both (Buffer d m) Scalar) (Point samples) :=
  .tab fun j => if j = i then .snd else .atIdx (.seq .fst .snd) j

theorem slots_ok {A : Wire} {p : Fin samples → Code A Scalar} {x : A K} {c : Fin samples → K}
    (hp : ∀ i, Cost g (p i) x (c i) w h) :
    Cost g (.tab p) x c (samples*(w+2)) h := by
  have hc := Cost.table hp
  rw [Fintype.card_fin] at hc
  exact hc

theorem insert_ok (y : Basis d m K) (hc : Low g h (Point samples) c) (ht : height g t ≤ h)
    (i : Fin samples) :
    Cost g (insert d m i) ((y,c),t) (Function.update c i t) (samples*4) h := by
  have hp := Peek.fst (A := Buffer d m) (B := Scalar) g (y,c) t
  rw [insert]
  refine slots_ok (w := 2) (c := Function.update c i t)
    (p := fun j => if j = i then (.snd : Code (Both (Buffer d m) Scalar) _)
      else .atIdx (.seq .fst .snd) j) ?_
  intro j
  split
  · next he =>
    subst j
    rw [Function.update_self]
    exact (Cost.snd (A := Buffer d m) (B := Scalar) (h := h) (g := g)
      (y,c) ht).weaken (by decide) le_rfl
  · next he =>
    rw [Function.update_of_ne he]
    exact (hp.right.cost hc).get j

def fill (F : Avoid d m) : List (Fin samples) → Code (Basis d m) (Point samples)
  | [] => .tab fun _ => .lit false
  | i::l => .keep (fill F l) (.keep (draw F) (insert d m i))

def fillW (m w k : ℕ) := samples*3 + k*(drawW m w + samples*4)

theorem fill_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (s : Fin 6 → Fin m) (r : Directory m) (hf : Fast.Avoids F w P) (l : List (Fin samples)) :
    ∃ c, Cost g (fill F l) (basis z a C b s r u v) c (fillW m w l.length) (drawH P m h) ∧
      Low g h (Point samples) c ∧ Partial (initial a C b) s u v c l := by
  have hh : h ≤ drawH P m h := (le_max_left ..).trans (le_max_left ..)
  let y := basis z a C b s r u v
  induction l with
  | nil =>
    have hz : Cost g (fill F []) y (0 : Fin samples → K) (samples*3) h := by
      rw [fill]
      refine slots_ok (w := 1) (c := (0 : Fin samples → K))
        (p := fun _ : Fin samples => (.lit false : Code (Basis d m) Scalar)) ?_
      intro i
      exact (Cost.lit g y false).weaken le_rfl hi.bound
    exact ⟨_,hz.weaken (by simp [fillW]) hh,hz.low,⟨by simp,by simp⟩⟩
  | cons i l ih =>
    obtain ⟨c,hc,hl,hp⟩ := ih
    obtain ⟨t,ht,hb,hg,hn⟩ := draw_ok hi hv s r hl hf
    have hu := insert_ok y hl hb i
    have hk := hc.keep (ht.keep hu)
    rw [max_eq_left hh,max_self] at hk
    rw [fill,List.length_cons,fillW,Nat.succ_mul,← add_assoc]
    exact ⟨_,hk,hu.low,hp.add hg hn i⟩

def sample (F : Avoid d m) := fill F (List.finRange samples)
def sampleW (m w : ℕ) := fillW m w samples

structure Batch (g : Gauge K) (h : ℕ) (M : Surface m K) (s : Fin 6 → Fin m)
    (u v : K) (c : Fin samples → K) : Prop where
  low : Low g h (Point samples) c
  good : ∀ i, Picked M s u v (c i)
  distinct : Function.Injective c

theorem sample_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (s : Fin 6 → Fin m) (r : Directory m) (hf : Fast.Avoids F w P) :
    Yields g (sample F) (basis z a C b s r u v)
      (Batch g h (initial a C b) s u v) (sampleW m w) (drawH P m h) := by
  obtain ⟨c,hc,hl,hp⟩ := fill_ok hi hv s r hf (List.finRange samples)
  rw [List.length_finRange] at hc
  exact ⟨c,hc,hl,fun i => hp.good i (by simp),fun i j => hp.distinct i (by simp) j (by simp)⟩

end Rank2.Internal.Sack.Spin
