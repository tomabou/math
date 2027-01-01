import FastLDMI.Batched.Row

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}
open Redo
variable {R : Fin m → W} {Y : Fin k → Term V W K}
variable {M : MM.Mat K m g.len}

def commit (g : Rack.Guide V) (R : Fin m → W) (M : MM.Mat K m g.len) (x : Matrix W V K) :=
  steps x (insertAt g R M) m le_rfl

theorem commit_le (a : Rack.Lists g C) (R : Fin m → W) (M : MM.Mat K m g.len)
    (x : Matrix W V K) :
    (commit g R M x).time ≤ 3 + m*(20+(C.card+1)*58+9) :=
  steps_le x (insert_le a R M) le_rfl

def seen (R : Fin m → W) (i : W) (k : ℕ) := ∃ t : Fin m, t.val < k ∧ R t = i

theorem commits (a : Rack.Lists g C) (e : ProductAt g R M L) (d : Function.Injective R)
    (x : Matrix W V K) (i : W) (k : j ∈ C) :
    (commit g R M x).val i j = x i j + (if ∃ t, R t = i then effects L i j else 0) := by
  classical
  let H := fun n (y : Matrix W V K) =>
    y i j = x i j + (if seen R i n then effects L i j else 0)
  have p : H m (commit g R M x).val := by
    apply steps_induction x _ H
    · simp [H,seen]
    intro t y h
    unfold H at *
    rw [insert_val a e _ _ _ k,h]
    by_cases v : i = R t
    · have z : ¬seen R i t.val := by
        rintro ⟨u,l,r⟩
        exact ne_of_lt l (congrArg Fin.val (d (r.trans v)))
      have w : seen R i (t.val+1) := ⟨t,Nat.lt_succ_self _,v.symm⟩
      rw [if_neg z,if_pos v,if_pos w,add_zero]
    have b : seen R i (t.val+1) ↔ seen R i t.val := by
      constructor
      · rintro ⟨u,p,r⟩
        have n : u.val ≠ t.val := fun z => v (r.symm.trans (congrArg R (Fin.ext z)))
        exact ⟨u,by omega,r⟩
      rintro ⟨u,p,r⟩; exact ⟨u,by omega,r⟩
    simp [b,v]
  simpa [H,seen] using p

theorem commit_rows (a : Rack.Lists g C) {M : MM.Mat K r.length g.len}
    (e : ProductAt g r.get M L) (d : r.Nodup)
    (x : Matrix W V K) (i : W) (k : j ∈ C) :
    (commit g r.get M x).val i j = x i j + (if i ∈ r then effects L i j else 0) := by
  have w := commits a e (List.nodup_iff_injective_get.mp d) x i k
  simpa only [List.mem_iff_get] using w


end
end FastLDMI.Batched
