import Rank2.OnlineExposure.Graph

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Audit Dispatch Expose.Play
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Search
variable [Field K] [DecidableEq K] {g : Gauge K} {z : A K}
  {V X Y : Set (Fin m)} {e : EdgeBits m} {E : Grow.Relation m}
  {x y v : MaskBits m} {p : Grow.Parent m} {o r t l : Fin m}

theorem build_ok (o : Fin m) (he : relation e = E)
    (hv : carrier v = V) (hx : carrier x = X)
    (hr : Reaches V X E) (ha : X ⊆ V) :
    Signals g (build (B:=B) o e v x) z (Grow.Forest E X V) (m*m*Dispatch.rate m) 0 := by
  subst E V X
  have hi := (matrix_ok g z (relation e)).pair
    ((emit_ok g z (carrier v)).pair (emit_ok g z (carrier x)))
  obtain ⟨p,hp,hc⟩ := Grow.parents_ok g o hr ha
  refine Signals.hand (hc:=by decide) (ha:=by decide) (Reader.parent o) (plantEC o e v x) p (hi.seq hc) ?_ ?_
  · exact hp
  rw [parent_fee]
  unfold Grow.work Dispatch.rate depth
  have h₁ : m ≤ m*m := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt o.isLt)
  have h₂ := Nat.mul_le_mul_right (Bridge.frames m) h₁
  nlinarith

theorem cut_ok (o : Fin m) (hx : carrier x = X) (hy : carrier y = Y)
    (hd : Disjoint X Y) {b : Bool} (he : Grow.cutEdge p X Y b t l) :
    Signals g (cut (B:=B) o p x y b) z (fun v => Grow.cutEdge p X Y b v.1 v.2)
      (m*Dispatch.rate m) 0 := by
  subst X Y
  have hi := (load_ok g z p).pair
    ((emit_ok g z (carrier x)).pair (emit_ok g z (carrier y)))
  obtain ⟨i,j,h,hc⟩ := Grow.find_ok g o hd he
  refine Signals.hand (hc:=by decide) (ha:=by decide) (Reader.pairAt o) (forkEC o p x y b) (i,j) (hi.seq hc) ?_ ?_
  · exact h
  rw [pair_fee]
  unfold Dispatch.rate depth
  have hh : 0 < m := Nat.zero_lt_of_lt o.isLt
  have hh' := Nat.le_mul_of_pos_left (Bridge.frames m) hh
  nlinarith

theorem graft_ok (p : Grow.Parent m) (hx : carrier x = X) (u t : Fin m) :
    Signals g (graft (B:=B) p x u t) z
      (fun a => a.1 = Function.update p t u ∧ carrier a.2 = insert t X)
      (m*Dispatch.rate m) 0 := by
  subst X
  have ha := Cost.addr g z t
  have hp := (load_ok g z p).set ha (Cost.addr g z u)
  have hb := (emit_ok g z (carrier x)).set ha (Cost.flag g z true)
  rw [write_mask] at hb
  refine Signals.hand (hc:=by decide) (ha:=by decide) (Reader.graft u) (extendEC p x u t) _ (hp.pair hb) ?_ ?_
  · refine ⟨rfl,?_⟩
    ext i
    exact mem_included _ _
  rw [graft_fee]
  unfold Dispatch.rate depth
  have : 0 < m := Nat.zero_lt_of_lt t.isLt
  nlinarith

theorem path_ok (hp : Grow.Forest E {r} X p) (hY : carrier y = Y)
    (ht : t ∈ X) (hy : t ∈ Y) :
    Signals g (path (B:=B) p y t r) z
      (fun a => Grow.Path p Y t a.2.1 a.1.val a.2.2 ∧
        (a.2.1 = r ∨ p a.2.1 ∉ Y ∧ Grow.back p a.2.1 (p a.2.1)))
      (m*Dispatch.rate m) 0 := by
  subst Y
  have hi := (load_ok g z p).pair ((emit_ok g z (carrier y)).pair
    ((Cost.addr g z t).pair (Cost.addr g z r)))
  obtain ⟨n,v,w,hn,hv,he,hc⟩ := Grow.follow_ok g hp ht hy
  have hs : Cost g (pack m) (Grow.report n v w) (⟨n,by omega⟩,v,w) 2 0 :=
    ((Cost.fst (B:=Index) (D:=Both (AddrV m) (Grow.MapW m)) (g:=g) (h:=0)
       (y:=n) trivial (v,w)).bounded ⟨0,Nat.succ_pos m⟩ (by omega)).pair
      (Cost.snd (A:=Index) n ⟨trivial,fun _ => trivial⟩)
  refine Signals.hand (hc:=by decide) (ha:=by decide) (Reader.trail t) (extractEC p y t r) _ (hi.seq (hc.seq hs)) ?_ ?_
  · exact ⟨hv,he⟩
  rw [trail_fee]
  unfold Dispatch.rate depth
  have hh : 0 < m := Nat.zero_lt_of_lt t.isLt
  have hh' := Nat.le_mul_of_pos_left (Bridge.frames m) hh
  nlinarith

end Search

end Rank2.OnlineExposure
