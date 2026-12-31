import Rank2.OnlineExtension.Restrict

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

namespace Pool
open Assembly
variable [Fact p.Prime] [CharP K p] [DecidableEq K]
    {s : Pool K p d} {z : Vector K d} {T : Lift} {C : ℕ}
    {f : Solver d m} {full : Bool} {peak : ℕ → ℕ} {M : Basic m K}

omit [DecidableEq K] in
theorem ascend {L : Type} [Field L] (i : K →+* L) {y : ℕ × Support m}
    (h : Keeps full M y) : Keeps full (M.map i) y := by
  unfold Keeps Pencil.First at *
  simp only [instance_map,Pencil.rank_extend]
  exact h

def Small.apply (t : Small s) (T : Lift) (f : Solver d m)
    (hp : p < d) (hz : ∀ i, z.get i = (i.val:K)) (B : Buf m K) (h : s.seen B) :
    Run (ℕ × Support m) :=
  let y := t.enumerate hp hz
  let u := T (K:=t.ground) d m p s.count s.card Fact.out inferInstance
    t.degree (Small.cardinal s) t.below y.val (t.bijective hp hz) f (t.input B h).buf
  ⟨u.val,y.work+u.work+64,max y.peak u.peak⟩

theorem Small.apply_ok (t : Small s) (ht : Tower T C r)
    (hf : Solves f full w peak) (hp : p < d) (hz : ∀ i, z.get i = (i.val:K)) (h : s.seen M.buf) :
    Post (t.apply T f hp hz M.buf h)
      (64*(s.card+1)*limit d + C*(d+m^2+w)*limit d^r + 64) (peak 0) (Keeps full M) := by
  have hy := t.enumerate_ok hp hz
  have hu := ht d m p s.count s.card Fact.out (Subfield.charP t.ground p)
    t.degree (Small.cardinal s) t.below _ (t.bijective hp hz) f hf (t.input M.buf h)
  exact ⟨ascend (M:=t.input M.buf h) t.ground.subtype hu.val,
    Nat.add_le_add_right (Nat.add_le_add hy.work hu.work) _,
    max_le (hy.peak.trans (Nat.zero_le _)) hu.peak⟩

def select (s : Pool K p d) (T : Lift) (f : Solver d m)
    (hp : p < d) (hz : ∀ i, z.get i = (i.val:K))
    (B : Buf m K) (h : s.seen B) (hc : s.card < d → Closed p s.cols) :
    Run (ℕ × Support m) :=
  if hv : s.card < d then
    Small.apply (s:=s) ⟨hv,h.1 hv,hc hv⟩ T f hp hz B h
  else
    chain (s.elements z hp d) fun v => f (fun _ => 0) v B

def budget (C r d m w : ℕ) :=
  64*(d+1)*limit d+C*(d+m^2+w)*limit d^r+w+64

theorem select_ok (ht : Tower T C r)
    (hf : Solves f full w peak) (hp : p < d) (hz : ∀ i, z.get i = (i.val:K))
    (h : s.seen M.buf) (hc : s.card < d → Closed p s.cols) :
    Post (s.select T f hp hz M.buf h hc) (budget C r d m w) (peak 0) (Keeps full M) := by
  rw [select]
  split
  · rename_i hv
    refine (Small.apply_ok ⟨hv,h.1 hv,hc hv⟩ ht hf hp hz h).mono ?_ le_rfl
    have hm := Nat.mul_le_mul_right (limit d) (Nat.mul_le_mul_left 64 (Nat.add_le_add_right hv.le 1))
    unfold budget
    omega
  · rename_i hv
    have hy := s.elements_ok hp hz d
    have hu := hf.special _ M (s.inject hp hz (le_of_not_gt hv))
    refine ⟨hu.val,(Nat.add_le_add_right (Nat.add_le_add hy.work hu.work) 16).trans ?_,
      max_le (hy.peak.trans (Nat.zero_le _)) hu.peak⟩
    unfold budget
    omega

end Pool

end Rank2.OnlineExtension.Span
