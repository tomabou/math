import GeneralMatching.Transport.Supply

/-! 供給列からの有料初期化と WM.Engine の実行不変式。 -/
namespace GM.Trans
open WM WM.Root WM.Engine WM.Machine WM.Machine.Code
open Flow (Changes)
open Stage (Impl Fees)
noncomputable section

variable {A σ : Type}

abbrev Args (A : Type) := Cfg × A × Changes × ListE

def boot (h : ℕ) (p : Impl A σ) (i : Args A) : Memory σ h :=
  let c := i.1
  let E := Root.graph c.2.1.2 i.2.2.2
  let g := gains c.1.1 i.2.2.1 E
  connect c (p.start.fn (i.2.1,[],g,E))
    (Desk.start c.1.2 c.2.1.2 c.2.1.1 h c.2.2.2.2.2 i.2.2.2)

namespace P

def gains : Code ℝ (fun i : ℕ × Changes × Oracle.Arcs => Trans.gains i.1 i.2.1 i.2.2) :=
  let dec := (((atom .zero).binary (atom .one) .minus).pair arg.snd.snd).seq Root.P.shifts
  (arg.fst.pair ((atom .empty).pair (arg.snd.fst.append dec))).seq Flow.P.applyAll

theorem gains_time (n : ℕ) (d : Changes) (l : Oracle.Arcs) :
    gains.time (n,d,l) ≤ 2000*(n+1)*(d.length+l.length+1) := by
  have h := Flow.P.applyAll_time n .empty (d ++ Root.shifts (0-1) l)
  rw [List.length_append,shifts_length] at h
  have h₁ := Root.P.shifts_time (0-1) l
  have ha := append_le (arg.snd.fst)
    ((((atom .zero).binary (atom .one) .minus).pair arg.snd.snd).seq Root.P.shifts) (n,d,l)
  unfold gains
  simp only [arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps] at ha ⊢
  ring_nf at *
  omega

def boot (h : ℕ) (p : Impl A σ) : Code ℝ (Trans.boot h p) :=
  ((arg.fst.snd.fst.snd.pair arg.snd.snd.snd).seq Root.P.graph).extend
    (let c := arg.fst.fst
     let g := (c.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd)).seq gains
     let x := (arg.fst.snd.fst.pair ((atom .nil).pair (g.pair arg.snd))).seq p.start.code
     let y := (c.fst.snd.pair (c.snd.fst.snd.pair (c.snd.fst.fst.pair
       (c.snd.snd.snd.snd.snd.pair arg.fst.snd.snd.snd)))).seq (Desk.P.start h)
     (c.pair (x.pair y)).seq (Engine.P.connect σ h))

theorem boot_time (h : ℕ) (p : Impl A σ) (c : Cfg) (a : A) (d : Changes) (l : ListE) :
    let z := Root.graph c.2.1.2 l
    let g := Trans.gains c.1.1 d z
    let i := (a,[],g,z)
    (boot h p).time (c,a,d,l) ≤ p.start.code.time i +
      (Engine.P.connect σ h).time
        (c,p.start.fn i,Desk.start c.1.2 c.2.1.2 c.2.1.1 h c.2.2.2.2.2 l) +
      Root.P.graph.time (c.2.1.2,l) + gains.time (c.1.1,d,z) +
      (Desk.P.start h).time (c.1.2,c.2.1.2,c.2.1.1,c.2.2.2.2.2,l) + 250 := by
  unfold boot
  scalar_time
  omega
end P

abbrev Account (D : Size) (G : Net) (d : Changes) :=
  Batch.Account (sys G d) D.L D.M D.K D.F

def Running (D : Size) (G : Net) (d : Changes) (R : Stage.Inv σ)
    (j r : ℕ) (x : Memory σ D.h) (v : ℕ) : Prop :=
  ∃ S u s g, Account D G d j r S u ∧ D.desk G S u s x.2 ∧
    GainInv G d D.n S g ∧ R (Root.image G.r S) g s x.1 v

variable {D : Size} {G : Net} {d : Changes} {f : Fees} {p : Impl A σ} {a : A}
    {R : Stage.Inv σ}

theorem setup (e : Ready D G f p a R) (d : Changes) : Scale.Setup (sys G d) D.L D.M D.K :=
  ⟨e.setup.large,e.setup.size,e.setup.card,e.setup.one,e.setup.cap⟩

theorem valid {S : Root.State} (v : Scale.Valid (sys G d) D.M D.K S) :
    D.good G S := ⟨v.sub,v.rel,v.lower,v.upper⟩

theorem init (e : Ready D G f p a R) (leg : Flow.legal D.n d) (len : d.length ≤ D.M) :
    let i := (D.cfg G.r,a,d,G.edges)
    ∃ v, Running D G d R 0 0 (Trans.boot D.h p i) v ∧
      (P.boot D.h p).time i + D.credit v ≤ D.initial f := by
  let z := Root.graph G.r G.edges
  let g := gains D.n d z
  let S := Scale.State.start (sys G d)
  have acc : Account D G d 0 0 S Batch.initial := Batch.initial_account (setup e d)
  have hv := valid (D:=D) (acc.reach.invariant (setup e d)).valid
  obtain ⟨_,_,spec⟩ := e.existsSpec
  have begin := spec.start (s:=Forest.base) (e.layout.allowed hv) (graph_lists e.layout.simple)
    (fun _ _ _ => rfl) g []
  have hx := Desk.Rep.start e.places D.b D.h D.t
  obtain ⟨s,v,hs,hy,ht⟩ := attach (D:=D) e.ports hx begin
  refine ⟨v,⟨S,_,s,g,acc,hy,init_gain e.layout leg,hs⟩,?_⟩
  have cost₁ := Root.P.graph_time G.r G.edges
  have cost₂ := P.gains_time D.n d z
  have cost₃ := Desk.P.start_time D.w G.r D.b D.h D.t G.edges
  have cost₄ := P.boot_time D.h p (D.cfg G.r) a d G.edges
  have count := e.edges
  have hl : z.length=G.edges.length := List.length_map _
  rw [hl] at cost₂
  have grow₁ := Nat.mul_le_mul_left (2000*(D.n+1)) (Nat.add_le_add_right (Nat.add_le_add len count) 1)
  have grow₂ := Nat.mul_le_mul_left (Forest.fee D.w D.b D.h+231*D.w+520) (Nat.add_le_add_right count 1)
  simp only [z,g,Size.cfg,Size.initial,Size.limits,Size.t,Size.credit,Size.cost,Forest.bill] at *
  ring_nf at ht cost₁ cost₂ cost₃ cost₄ grow₁ grow₂ ⊢
  omega

end
end GM.Trans
