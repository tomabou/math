import Rank2.Device.Serialize.Tree
import Rank2.Device.Serialize.Slot
import Rank2.OnlineExposure.Catalog

/-! The six-site table on the wire. Its sample bound is the first
word in the message. All arithmetic tests in the decoder use this
word, never the abstract polynomial degree. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Rank2.Device.Serialize
open OnlineExposure.Program

def term : Packet Term := Tree.codec variableSlot

structure Raw where
  D : ℕ
  s : ℕ
  t : ℕ
  slots : Vector (Expose.Slot 6) s
  terms : Vector Term s
  patterns : Vector (Vector (Fin (D+1)) 6) t

def payload (D s t : ℕ) : Packet
    (Vector (Expose.Slot 6) s × Vector Term s × Vector (Vector (Fin (D+1)) 6) t) :=
  (slot.vector s).pair ((term.vector s).pair (((Packet.fin (D+1)).vector 6).vector t))

def putRaw (x : Raw) : List ℕ :=
  x.D :: x.s :: x.t ::
    (payload x.D x.s x.t).put (x.slots,x.terms,x.patterns) []

def getRaw : List ℕ → Option Raw
  | D::s::t::l =>
    ((payload D s t).finish l).map fun (a,b,c) => ⟨D,s,t,a,b,c⟩
  | _ => none

@[simp] theorem get_putRaw (x : Raw) : getRaw (putRaw x) = some x := by
  simp [getRaw,putRaw]

def rows (x : Catalog) : Raw :=
  ⟨x.D,x.s,x.t,x.slots,x.terms,
    cast (show Vector (Vector Expose.Device.Samples 6) x.t =
      Vector (Vector (Fin (x.D+1)) 6) x.t by rw [x.hD]) x.patterns⟩

def Origin (r : Raw) : Prop := ∃ x : Catalog, rows x = r

theorem Origin.degree {r : Raw} (h : Origin r) : r.D = Expose.Device.degree := by
  obtain ⟨x,rfl⟩ := h
  exact x.hD

def patterns (r : Raw) (h : Origin r) : Vector (Vector Expose.Device.Samples 6) r.t :=
  cast (show Vector (Vector (Fin (r.D+1)) 6) r.t =
    Vector (Vector Expose.Device.Samples 6) r.t by rw [h.degree]) r.patterns

@[simp] theorem patterns_rows (x : Catalog) (h : Origin (rows x)) :
    patterns (rows x) h = x.patterns := by
  cases x with
  | mk D s t a b c hd hs ht hm hu hv => subst D; rfl

def restore (r : Raw) (h : Origin r) : Catalog where
  D := r.D
  s := r.s
  t := r.t
  slots := r.slots
  terms := r.terms
  patterns := patterns r h
  hD := h.degree
  hs := by obtain ⟨x,rfl⟩ := h;exact x.hs
  ht := by obtain ⟨x,rfl⟩ := h;exact x.ht
  meaning := by obtain ⟨x,rfl⟩ := h;exact x.meaning
  slot := by obtain ⟨x,rfl⟩ := h;exact x.slot
  pattern := by
    have hx := h
    obtain ⟨x,rfl⟩ := hx
    rw [patterns_rows]
    exact x.pattern

@[simp] theorem restore_rows (x : Catalog) (h : Origin (rows x)) :
    restore (rows x) h = x := by
  cases x with
  | mk D s t a b c hd hs ht hm hu hv => subst D; rfl

end Rank2.Device.Serialize
