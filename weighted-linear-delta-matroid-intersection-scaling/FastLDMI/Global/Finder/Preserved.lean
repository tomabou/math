import FastLDMI.Global.Finder.Ensure

/-! # Positive exchange with a proof of unmarked persistence -/

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Reframe
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}
variable {N₀ : ℕ → Matrix V V K} {π : ℕ → V → ℤ} {g : Fin k → Action V K}
  {X : Store V K}
open Fold
local notation "ticket" => (Fold.labels s g π)
local notation "entries" => (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q))
open Pulse
variable [DecidableEq K] {ε S Y b₁ c₁ : ℝ} {β R M H u p d : ℕ} {T : MM.Kernels}
open Conjugate
variable {x : Store V K}
variable (r : Redo.Scale T ε S Y b₁ c₁ v.len v.len H (R*M) M u d)
  (fuel : Scant.Setup T.thin K v v M β R) (h : Fold.Schedule w Q g π N₀)
  (sw : Exchange P Q D X (w.L k)) (z : w.x k = stripe X)
  (q : ∀ i, ¬ Mark s D i → Veil.act (Fold.labels s g π i) = Veil.act (s i))
  (cap : Bounded s (R*M)) (len : k ≤ v.len)


def Preserved (P Q : Input V K) (D : Finset V) (X : Store V K) (L : Matrix V V K)
    (y : State V K) :=
  Rebuilt P Q D X L y ∧ (Global.Finder.Quiet.Stable P D → Global.Finder.Quiet.Stable Q D →
    Global.Finder.Quiet.AllAt D All X.toBed X.nodes y.1)

include fuel h sw z cap len in
theorem replay_preserved (kept : Global.Finder.Quiet.Kept w g π N₀) :
    (replay v T s (Response.began w Q) g (List.ofFn ticket)
      (Fold.form N₀ (-Q.mat) k)).Ensures (Preserved P Q D X (w.L k))
      (replayFee v.len M β R) := by
  have b : Bounded s (R*M) := cap
  have c := h.contacts v sw.pivot sw.forest z fuel b len
  unfold replay replayFee
  apply local_read
  apply Pulse.fixed c.1 c.2
  apply after_time (Replay.Code.time _ _ _ _ _ len)
  exact ⟨⟨⟨_,h.top v z,rfl,h.normal v,h.geometry v sw.pivot sw.forest z,
    fun pr => RidgeTag.result pr h v z sw.pivot sw.forest⟩,fun st st' => Global.Finder.Quiet.result st st' h kept v z sw.pivot sw.forest⟩,le_rfl⟩


include r fuel sw z cap len in
theorem update_preserved (p : Prefer.Packet V K k) (b : Prefer.Persistent w Q p) :
    (update v M T s (Response.began w Q) D (List.ofFn s) (Table.inBasis (w.L k) (-P.mat)) p).Ensures
      (Preserved P Q D X (w.L k)) (cost b₁ c₁ ε H v.len M β R D.card u) := by
  obtain ⟨q,N,h,b,k₀,t⟩ := b
  have a := matrix_ok r fuel h sw z t cap len
  unfold update cost
  apply local_read
  apply local_read
  rw [b]
  apply Pulse.fixed a.1 a.2
  exact replay_preserved fuel h sw z cap len k₀


include r fuel sw z cap len in
theorem launch_preserved :
    (launch v M T r.pos s (List.ofFn s) (w.x 0) P.mate P.mat Q.mat D
      (Table.inBasis (w.L k) (-P.mat))).Ensures (Preserved P Q D X (w.L k))
      (price b₁ c₁ ε H v.len M β R D.card u) := by
  have cut : Ridge.Short s := by
    apply Ridge.short_of_trimmed (n:=Fintype.card V+1) w _ (Nat.lt_succ_self _)
    rw [z]
    exact Ridge.trimmed sw.normal (fun _ => trivial)
  let e := (Forward.numbering v).val
  have c : (Response.limits e s).Bounded (R*M) := by
    intro i; simpa [MM.Schur.mask] using cap (e.symm i)
  have i := Prefer.run_persistent (r.reduce len) sw.pivot.toSwitch w e c cut v
  have y : (Ground.Code.prepare v P.mate Q.mat D (w.x 0)).val = Redo.base w Q :=
    Ground.Code.prepare_val v (Response.leaves w sw.pivot.toSwitch)
  unfold launch
  apply Ensures.mono (n:=2+24*(v.len+1)^2+1+(620*(v.len+1)^2+1+
    (Prefer.fee b₁ c₁ ε H v.len k M (R*M) D.card+1+(2+
      cost b₁ c₁ ε H v.len M β R D.card u))))
  · apply after_time (Forward.numbering_le v)
    apply Pulse.fixed y (Ground.Code.prepare_time ..)
    apply i.then_do
    intro p b
    apply local_read
    exact update_preserved r fuel sw z cap len p b
  have hi : Prefer.fee b₁ c₁ ε H v.len k M (R*M) D.card ≤
      Prefer.fee b₁ c₁ ε H v.len v.len M (R*M) D.card := by
    unfold Prefer.fee Tier.Forced.calcFee Tier.Forced.rate
    gcongr
  unfold price
  linarith only [hi,show 0 < (v.len+1)^2 by positivity]


variable (cap' : Meter.Cap M univ X ((R-1)*M))
include r fuel cap' in
theorem tape_preserved (ex : Exchange P Q D X L) (x : Stripe V K × List (Event V K))
    (e : ∃ Z, Extracted P D x.1 Z x.2 (stripe X) L) (l : x.2.length ≤ v.len) :
    (tape v M T r.pos P.mate P.mat Q.mat D (Table.inBasis L (-P.mat)) x).Ensures
      (Preserved P Q D X L) (16*(v.len+1)^2 + price b₁ c₁ ε H v.len M β R D.card u) := by
  obtain ⟨_,y⟩ := e
  obtain ⟨w,h,_,m,z⟩ := y.path
  have c := fit w m cap' (by have := fuel.scale;omega)
  have t := launch_preserved r fuel (w:=w) (z.symm ▸ ex) m c l
  rw [List.ofFn_get,h,z] at t
  unfold tape
  apply Ensures.mono (n:=2+1+(2+1+(4+x.2.length*7+1+price b₁ c₁ ε H v.len M β R D.card u)))
  · apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Pulse.fixed (vector_val x.2) (vector_time x.2).le
    exact t
  linarith only [l,Nat.zero_le v.len,Nat.zero_le (v.len^2)]

include r fuel cap' in
theorem run_preserved (ex : Exchange P Q D X L) :
    (run v M T r.pos P.mate P.mat Q.mat D X (Table.inBasis L (-P.mat))).Ensures
      (Preserved P Q D X L) (fee b₁ c₁ ε H v.len M β R D.card u) := by
  obtain ⟨x,n,b⟩ := Unroll.verified v ex.pivot ex.forest
  unfold run
  apply after_le b (m:=16*(v.len+1)^2 + price b₁ c₁ ε H v.len M β R D.card u)
  · unfold fee
    linarith only [show 0 < (v.len+1)^2 by positivity]
  exact tape_preserved r fuel cap' ex _ x (n.trans_eq v.length_eq.symm)

end
end FastLDMI.Reframe
