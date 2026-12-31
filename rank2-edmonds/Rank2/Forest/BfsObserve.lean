import Rank2.Forest.BfsDecode

/-! The search returns four flags and five bounded integers per vertex.
All are read back, bit by bit for integer registers, before the next
finite-control branch can use any of them. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

noncomputable section
namespace Device
open Code Run
variable {A B C : Wire} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {u w : ℕ} {I J : Type}

def zip (p : Select A I) (q : Select A J) : Select A (I × J) :=
  p.bind fun i => q.bind fun j => .label (i,j)

theorem zip_ok {p : Select A I} {q : Select A J} {i : I} {j : J}
    (hp : Selects g p x (fun a => a = i) u 0)
    (hq : Selects g q x (fun b => b = j) w 0) :
    Selects g (zip p q) x (fun a => a = (i,j)) (u+w) 0 := by
  refine hp.bind (v := w) (b := 0) ?_
  rintro _ rfl
  exact hq.map fun _ h => congrArg (Prod.mk _) h

theorem left_ok {p : Code A (Both B C)} {y : Both B C K}
    (hp : Meets (p.run (height g) x) y w 0) :
    Meets ((p.seq .fst).run (height g) x) y.1 w 0 :=
  Code.seq_meets hp (w' := 0) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩

theorem right_ok {p : Code A (Both B C)} {y : Both B C K}
    (hp : Meets (p.run (height g) x) y w 0) :
    Meets ((p.seq .snd).run (height g) x) y.2 w 0 :=
  Code.seq_meets hp (w' := 0) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩

abbrev Raw (m : ℕ) := (Bool × Fin m × Fin m × ℕ) × (Bool × Pointer m × Pointer m)
abbrev ListOut (m : ℕ) := Fin m → Raw m

def readCard (p : Code A (TicketW m)) : Select A (Bool × Fin m × Fin m × ℕ) :=
  zip (.readFlag (p.seq .fst))
    (zip (recoverSite ((p.seq .snd).seq .fst))
      (zip (recoverSite (((p.seq .snd).seq .snd).seq .fst))
        (recoverNat m (((p.seq .snd).seq .snd).seq .snd))))

def readPlug (p : Code A (Plug m)) : Select A (Pointer m) :=
  zip (.readFlag (p.seq .fst)) (recoverSite (p.seq .snd))

def readRecord (p : Code A (RecordW m)) : Select A (Bool × Pointer m × Pointer m) :=
  zip (.readFlag (p.seq .fst))
    (zip (readPlug ((p.seq .snd).seq .fst)) (readPlug ((p.seq .snd).seq .snd)))

theorem readCard_ok {p : Code A (TicketW m)} {a : Ticket m}
    (hp : Meets (p.run (height g) x) (card a) 2 0) (ha : a.depth < m) :
    Selects g (readCard p) x (fun t => t = card a) (18*depthBound m+3) 0 := by
  have h := right_ok hp
  have ho := zip_ok (read_flag (left_ok hp)) (zip_ok (recoverSite_ok (left_ok h))
    (zip_ok (recoverSite_ok (left_ok (right_ok h))) (recoverNat_ok (right_ok (right_ok h)) ha)))
  exact ho.weaken (by omega) le_rfl

theorem readRecord_ok {p : Code A (RecordW m)} {a : Advice m}
    (hp : Meets (p.run (height g) x) (put a) 2 0) :
    Selects g (readRecord p) x (fun t => t = put a) (12*depthBound m+9) 0 := by
  have hl := left_ok (right_ok hp)
  have hr := right_ok (right_ok hp)
  have ho := zip_ok (read_flag (left_ok hp))
    (zip_ok (zip_ok (read_flag (left_ok hl)) (recoverSite_ok (right_ok hl)))
      (zip_ok (read_flag (left_ok hr)) (recoverSite_ok (right_ok hr))))
  exact ho.weaken (by omega) le_rfl

def view (f : Bfs.Labels m) (l : Ledger m) : ListOut m :=
  fun i => (card (f i),put (l i))

def observe (m : ℕ) : Select (Both A (Summary m)) (ListOut m) :=
  .collect fun i => zip (readCard ((Code.seq .snd .fst).atIdx i))
    (readRecord ((Code.seq .snd .snd).atIdx i))

theorem observe_ok (g : Gauge K) (x : A K) (f : Bfs.Labels m) (l : Ledger m)
    (hd : ∀ i, (f i).depth < m) :
    Selects g (observe m) (x,readings f l) (fun y => y = view f l)
      (m * (30*depthBound m+12)) 0 := by
  let p (i : Fin m) : Code (Both A (Summary m)) (TicketW m) :=
    (Code.seq .snd .fst).atIdx i
  let q (i : Fin m) : Code (Both A (Summary m)) (RecordW m) :=
    (Code.seq .snd .snd).atIdx i
  have hp (i : Fin m) : Meets ((p i).run (height g) (x,readings f l)) (card (f i)) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hq (i : Fin m) : Meets ((q i).run (height g) (x,readings f l)) (put (l i)) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ho := Selects.collect (F := fun i => zip (readCard (p i)) (readRecord (q i)))
    (U := fun i y => y = view f l i)
    (v := fun _ => 30*depthBound m+12)
    (fun i => (zip_ok (readCard_ok (hp i) (hd i))
      (readRecord_ok (hq i))).weaken (by omega) le_rfl)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at ho
  exact ho.change fun _ h => funext h

def readout (z : Sheet m) : Select A (ListOut m) :=
  Flow.keep (solve z) ((observe m).bind fun a => .send a .fst)

def expected (z : Sheet m) := view (inspect z) (gather z (inspect z))

def charge (m : ℕ) := 500*m*depthBound m + 3

theorem readout_ok (g : Gauge K) (x : A K) (z : Sheet m) :
    Selects g (readout z) x (fun y => y = expected z) (charge m) 0 := by
  have hs := solve_ok g z x
  have hh := observe_ok g x (inspect z) (gather z (inspect z))
    (Device.output_depth (symmetric z))
  refine (Arrives.keep hs (Arrives.bind (v := 0) (b := 0) hh ?_)).weaken ?_ le_rfl
  · rintro y _ ⟨hy,rfl⟩
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨hy,rfl⟩
  · unfold charge depthBound
    ring_nf
    omega

end Device
end

end Rank2.Forest.Bfs
