import FastLDMI.Audit.Sites.Program
import FastLDMI.Arms.DNS.Main

/-!
The simulation preserves every elapsed time, including cut, packing,
topological search, fresh restart and append times. It does not assume
that a reached child is clean in order to recover its row list.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.DNS

variable [DecidableEq K] {L R : List (Label V K)} {l : List V}

theorem fresh_drop (z : FreshRows h B k l L m) (a : Ready d l) :
    Fresh d h B k l.toFinset (project L) m ∧ Named d L := by
  induction z using FreshRows.rec (motive_2 := fun xs mate v l T P m _ =>
    Ready d l → Chain d h B k xs mate v l.toFinset T (project P) m ∧ Named d P) with
  | empty => exact ⟨by simpa [project] using Fresh.empty (h:=h) (B:=B) (d:=d) (k:=k),
      by simp [Named]⟩
  | init _ ih => exact ⟨.init a.symm (ih a).1,(ih a).2⟩
  | @leaf xs mate v l T b =>
    rename_i c
    have p := Chain.leaf (d:=d) (h:=h) (B:=B) (k:=k) (mate:=mate) (v:=v) (T:=T) (xs:=xs)
      (s:=l.toFinset) (by rw [← c.len]; exact b)
    rw [← c] at p
    rw [writeLeaf_result,writeLeaf_time,c.len]
    exact ⟨p,Named.cons.mpr ⟨c,by simp [Named]⟩⟩
  | @split xs mate v l T c P u L R j b m e w r _ _ g p =>
    rename_i t
    obtain ⟨left,right⟩ := cut_ready t w
    obtain ⟨u₁,u₂,u₃⟩ := r.exact left
    obtain ⟨q,y⟩ := g u₃
    obtain ⟨i,x⟩ := p right
    rw [(splice_exact P L R).1,(splice_exact P L R).2]
    exact ⟨.split (by rw [← t.len];exact e) (by rw [← t]; exact w) u₁ q i,
      splice_named u₂ y x⟩

theorem FreshRows.exact (z : FreshRows h B k l L m) (a : l = order d s) :
    Fresh d h B k s (project L) m ∧ Named d L := by
  subst l
  simpa using fresh_drop z (ready d s)

theorem FreshRows.unique (z : FreshRows h B k l L m) (w : FreshRows h B k l R n)
    (v : Ready d l) : L = R ∧ m = n := by
  obtain ⟨a,b⟩ := z.exact v
  obtain ⟨e,g⟩ := w.exact v
  obtain ⟨x,y⟩ := a.same e
  exact ⟨b.unique g x,y⟩

theorem fresh_iff {P : List (Site V K)} (a : l = order d s) :
    Fresh d h B k s P m ↔ ∃ L, FreshRows h B k l L m ∧ project L = P ∧ Named d L := by
  constructor
  · intro z
    subst l
    obtain ⟨L,q,e⟩ := fresh_pad z
    exact ⟨_,q,e,(fresh_drop q (ready d s)).2⟩
  rintro ⟨L,q,rfl,_⟩
  exact (q.exact a).1

variable [Fintype V]

theorem fresh_list (a : l = order d s) (w : Clean h B s) (e : s.card ≤ 2^k) :
    ∃ L m, FreshRows h B k l L m ∧ Slice h B s (project L) ∧ Named d L ∧
      m ≤ 7*DNS.rate k*l.length^2+10 := by
  obtain ⟨P,m,q,u,b⟩ := fresh d w e
  obtain ⟨L,r,rfl,t⟩ := (fresh_iff a).mp q
  exact ⟨_,_,r,u,t,by simpa [a] using b⟩

end FastLDMI.Audit.Sites
