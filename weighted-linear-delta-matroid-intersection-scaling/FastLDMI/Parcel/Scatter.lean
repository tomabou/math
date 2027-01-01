import FastLDMI.Parcel.Engine

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Parcel
open Shear Pulse Batched Redo
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {R : Fin m → W} {J : Fin a → V} {Y : Fin k → Term V W K}
  {M : MM.Mat K m a} {q : V → ℤ}

theorem once {X Y : Type} [DecidableEq Y] (u : Fin k → Y) (h : Function.Injective u)
    (i : Y) (g : X → K) (c : K) (s : Fin k → X → Pulse X)
    (e : ∀ t x, g (s t x).val = g x + if i = u t then c else 0) (x : X) :
    g (steps x s k le_rfl).val = g x + if ∃ t, u t = i then c else 0 := by
  classical
  let H := fun n (y : X) => g y = g x + (if seen u i n then c else 0)
  have p : H k (steps x s k le_rfl).val := by
    apply steps_induction x _ H
    · simp [H,seen]
    intro t y hy
    unfold H at *
    rw [e,hy]
    by_cases v : i = u t
    · have z : ¬seen u i t.val := by
        rintro ⟨b,l,r⟩
        exact ne_of_lt l (congrArg Fin.val (h (r.trans v)))
      have w : seen u i (t.val+1) := ⟨t,Nat.lt_succ_self _,v.symm⟩
      rw [if_neg z,if_pos v,if_pos w,add_zero]
    have b : seen u i (t.val+1) ↔ seen u i t.val := by
      constructor
      · rintro ⟨a,p,r⟩
        have n : a.val ≠ t.val := fun z => v (r.symm.trans (congrArg u (Fin.ext z)))
        exact ⟨a,by omega,r⟩
      rintro ⟨a,p,r⟩; exact ⟨a,by omega,r⟩
    simp [b,v]
  simpa [H,seen] using p

def write (R : Fin m → W) (M : MM.Mat K m a) (j : Fin a) (i : Fin m)
    (x : W → K) := do
  let w ← read R i
  let y ← read x w
  let l ← read M i
  let t ← read l j
  let z ← fadd y t
  Pulse.put x w z

def send (R : Fin m → W) (J : Fin a → V) (M : MM.Mat K m a) (j : Fin a)
    (A : Matrix V W K) := do
  let v ← read J j
  let x ← read A v
  let y ← steps x (write R M j) m le_rfl
  let z ← Pulse.put A v y
  ref (Matrix.of z)

def scatter (R : Fin m → W) (J : Fin a → V) (M : MM.Mat K m a)
    (A : Matrix V W K) := steps A (send R J M) a le_rfl

theorem send_time (R : Fin m → W) (J : Fin a → V) (M : MM.Mat K m a) (j : Fin a)
    (A : Matrix V W K) : (send R J M j A).time ≤ 20+m*33 := by
  simp only [send,bind_time,ref_time,Pulse.read,Pulse.put]
  have p := steps_le (A (J j)) (p:=write R M j) (n:=24) (fun _ _ => le_rfl) le_rfl
  omega

theorem scatter_time (R : Fin m → W) (J : Fin a → V) (M : MM.Mat K m a)
    (A : Matrix V W K) : (scatter R J M A).time ≤ 3+a*(20+m*33+9) :=
  steps_le A (send_time R J M) le_rfl

theorem write_ok (f : ∀ u v, M u v = effects L (R u) (J v)) (x : W → K) (i : W)
    (j : Fin a) (k : Fin m) :
    (write R M j k x).val i = x i + if i = R k then effects L i (J j) else 0 := by
  simp only [write,bind_val,Pulse.read,Pulse.put,fadd,f]
  by_cases v : i = R k
  · subst i;rw [Function.update_self,if_pos rfl]
  rw [Function.update_of_ne v,if_neg v,add_zero]

theorem send_ok (f : ∀ u v, M u v = effects L (R u) (J v)) (p : Function.Injective R)
    (A : Matrix V W K) (i : W) (j : V) (k : Fin a) :
    (send R J M k A).val j i = A j i +
      if j = J k then (if ∃ t, R t = i then effects L i j else 0) else 0 := by
  simp only [send,bind_val,Pulse.read,Pulse.put,ref_val,Matrix.of_apply]
  by_cases r : j = J k
  · subst j
    rw [if_pos rfl,Function.update_self]
    exact once R p i (fun x => x i) _ _ (fun t x => write_ok f x i k t) _
  rw [Function.update_of_ne r,if_neg r,add_zero]

theorem scatter_ok {M : MM.Mat K r.length l.length}
    (f : ∀ u v, M u v = effects L (r.get u) (l.get v)) (p : r.Nodup) (t : l.Nodup)
    (A : Matrix V W K) (i : W) (j : V) :
    (scatter r.get l.get M A).val j i = A j i +
      if j ∈ l then (if i ∈ r then effects L i j else 0) else 0 := by
  simp only [List.mem_iff_get]
  exact once l.get (List.nodup_iff_injective_get.mp t) j (fun y : Matrix V W K => y j i)
    _ _ (fun t y => send_ok f (List.nodup_iff_injective_get.mp p) y i j t) A


end
end FastLDMI.Parcel
