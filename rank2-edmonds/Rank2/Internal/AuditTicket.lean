import Rank2.Internal.AuditMeta

/-! Inserting a certified machine computation in front of an
exposure continuation. The graph work is charged on the same
execution as all numerical operations performed later. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dispatch
open Internal Rank2.Forest Expose.Play Expose.Device
open Internal.Bridge (frames)
open scoped Classical

variable {A B : Wire} {K I : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {x : A K} {S : I → Prop} {T : B K → Prop} {w u h : ℕ}

def perform (s : Select A I) (fallback : Code A B) (go : I → Code A B) : Code A B :=
  .seq (.pair .arg .arg) (s A B fallback (fun i => .seq .snd (go i)))

theorem perform_ok {s : Select A I} {go : I → Code A B} (fallback : Code A B)
    (hs : Selects g s x S w 0) (hc : ∀ i, S i → Yields g (go i) x T u h) :
    Yields g (perform s fallback go) x T (w+u) h := by
  let k : I → Code (Both A A) B := fun i => .seq .snd (go i)
  obtain ⟨i,y,b,⟨⟨hi,hy⟩,hb⟩,he⟩ := hs A B fallback k x
  subst y
  obtain ⟨z,hz,ht⟩ := hc i hi
  have hsnd : Run.Meets ((k i).run (height g) (x,x)) z u h := by
    simpa only [k,Code.run,Run.bind,Run.pure,Run.Meets,zero_add,Nat.zero_max] using hz.run
  have he' := he.finish hsnd
  have hin : Run.Meets ((.pair .arg .arg : Code A (Both A A)).run (height g) x)
      (x,x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨z,⟨(Code.seq_meets hin he').weaken (by omega) (by omega),hz.low⟩,ht⟩

variable {m d i b n : ℕ} {f : Gear d m (frames m)}
    {J : Request m} {P : Claim m} {G : Roads m}

abbrev Ticket (d m : ℕ) (I : Type) := Select (Desk d m (frames m)) I

def accept (s : Ticket d m I) (J : Request m) (S : I → Prop) (n : ℕ) :=
  ∀ {K : Type} [Field K] [DecidableEq K] (g : Gauge K) (x : Desk d m (frames m) K)
    {M : Surface m K}, J K M → Selects g s x S (n*rate m) 0

theorem before (o : Fin m) {s : Ticket d m I}
    (hs : accept s J S n) (hc : ∀ z, S z → Solves f i w J) :
    Solves f i (n * unitFee (frames m) + w) J := by
  let fallback : Answer d m (frames m) := reply (incumbent d m (frames m)) o o o
  let go : I → Answer d m (frames m) := fun z =>
    if hz : S z then (hc z hz).choose else fallback
  refine ⟨perform s fallback go,?_⟩
  intro K _ _ g h j z a C b u D e hh
  have hp := hs g (entry z u D) hh
  have hu := Nat.mul_le_mul_left n (rate_le m)
  rw [add_assoc]
  apply perform_ok fallback (hp.weaken hu le_rfl)
  intro r hr
  rw [show go r = (hc r hr).choose from dite_eq_left hr]
  exact (hc r hr).choose_spec e hh

theorem pay (o : Fin m) {s : Ticket d m I}
    (hs : ∀ {K : Type} [Field K] [DecidableEq K] (g : Gauge K) (x : Desk d m (frames m) K)
      {W : Cells m K}, P K W → Selects g s x S (n*rate m) 0)
    (hc : ∀ z, S z → game f G i b P) : game f G i (n+b) P := by
  unfold game
  rw [bill_add]
  refine before (s := s) o ?_ hc
  intro K _ _ g x _ h
  exact hs g x h.2

end Rank2.Audit.Dispatch
