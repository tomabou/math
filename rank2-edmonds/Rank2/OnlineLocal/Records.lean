import Rank2.OnlineLocal.Relay
import Rank2.Register.Ledger
import Rank2.Internal.FuseMap

/-! Control records for the current constraints. The only arrays
are sparse dictionaries. A history handle stores two set pointers,
the owner's address and the number of completed hops. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.History
variable {m k : ℕ} {I J : Type} {a b : ℕ}

theorem Charge.step (i : I) (a : ℕ) : Charge (Run.step i a) a := ⟨le_rfl,rfl⟩

theorem Charge.join {s : Run I} {t : Run J} (h : Charge s a) (g : Charge t b) :
    Charge (Online.join s t) (a+b+16) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add h.work g.work) _,by simp [Online.join,h.peak,g.peak]⟩

theorem Charge.chain {s : Run I} {f : I → Run J} (h : Charge s a) (g : Charge (f s.val) b) :
    Charge (Online.chain s f) (a+b+16) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add h.work g.work) _,by simp [Online.chain,h.peak,g.peak]⟩

def toll (m : ℕ) := price (2*m)

theorem toll_large (m : ℕ) : 128 ≤ toll m := price_pos _

theorem price_le_toll (m : ℕ) : price m ≤ toll m := price_mono (by omega)

structure Slip (m : ℕ) where
  key : ℕ
  hops : ℕ
  part : Bag (Fin m)
  past : Bag (Fin m)

noncomputable def Slip.spec (t : Slip m) : Handle m := ⟨t.key,t.hops,t.part.view,t.past.view⟩

def Slip.seed (m : ℕ) : Slip m := ⟨0,0,.empty _,.empty _⟩

@[simp] theorem Slip.initial (m : ℕ) : (Slip.seed m).spec = History.seed m := by
  simp [Slip.seed,Slip.spec,History.seed]

abbrev Note (m : ℕ) := Clause m (Slip m)

noncomputable def note {m : ℕ} (z : Note m) : History.Policy m := ⟨z.ends,z.origin.spec⟩

structure Routing (m : ℕ) where
  root : Memo (Line m) (Line m)
  live : Bag (Line m)

structure Records (m : ℕ) where
  route : Routing m
  recs : Memo (Line m) (Note m)

namespace Routing
noncomputable def spec (s : Routing m) : Route m := ⟨s.root.table id,s.live.view⟩

def get (s : Routing m) (i : Line m) : Run (Line m) :=
  chain (s.root.read i) fun r => .step (r.getD i) 8

theorem get_val (s : Routing m) (i : Line m) : (s.get i).val = s.spec.root i := rfl

theorem get_cost (s : Routing m) (i : Line m) : Charge (s.get i) (toll m +24) := by
  unfold get
  exact Charge.chain (s.root.read_cost i) (Charge.step _ _)

def set (s : Routing m) (d : Change m) (i : Line m) : Run (Routing m) :=
  chain (s.root.put i d.j) fun r =>
    chain (if d.off then s.live.put i false else .step s.live 8)
      fun l => .step ⟨r,l⟩ 8

theorem set_val (s : Routing m) (d : Change m) (i : Line m) :
    (s.set d i).val.spec = Fuse.setOne s.spec d i := by
  cases he : d.off <;> simp [set,chain,spec,Fuse.setOne,he,Run.step]

theorem set_cost (s : Routing m) (d : Change m) (i : Line m) :
    Charge (s.set d i) (2*toll m+40) := by
  have hs : Charge (if d.off then s.live.put i false else .step s.live 8) (toll m) := by
    split
    · exact s.live.put_cost _ _
    exact (Charge.step _ _).weaken (by have := toll_large m;omega)
  unfold set
  rw [show 2*toll m+40 = toll m+(toll m+8+16)+16 by omega]
  exact Charge.chain (s.root.put_cost i _) (Charge.chain hs (Charge.step _ _))

end Routing

namespace Records
noncomputable def spec (s : Records m) : Cover m :=
  ⟨s.route.spec,fun i => (s.recs.view i).map note⟩

theorem read_val (s : Records m) (i : Line m) :
    (s.recs.read i).val.map note = s.spec.recs i := rfl

theorem read_cost (s : Records m) (i : Line m) : Charge (s.recs.read i) (toll m) :=
  s.recs.read_cost _

def set (s : Records m) (i : Line m) (z : Note m) (t : Routing m) : Run (Records m) :=
  chain (s.recs.put i z) fun r => .step ⟨t,r⟩ 8

theorem set_val (s : Records m) (i : Line m) (z : Note m) (t : Routing m) :
    (s.set i z t).val.spec = ⟨t.spec, Function.update s.spec.recs i (some (note z))⟩ := by
  simp only [set,spec,chain,Run.step,Memo.view_put]
  congr 1
  funext j
  by_cases h : j=i <;> simp [h]

theorem set_cost (s : Records m) (i : Line m) (z : Note m) (t : Routing m) :
    Charge (s.set i z t) (toll m+24) :=
  Charge.chain (s.recs.put_cost i z) (Charge.step _ _)

end Records

end Rank2.OnlineLocal
