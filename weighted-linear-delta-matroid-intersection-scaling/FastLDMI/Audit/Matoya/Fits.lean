import FastLDMI.Audit.Matoya.Constructors

/-! # The operand bounds are properties of the recorded calls only -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

namespace Report
variable {L : ℕ} {u : Report K Unit} {h : Report K ℕ} {q : Report K Bool}
    {a : Report K A} {b c : Report K B}

theorem Fits.pair (x : a.Fits L) (y : b.Fits L) : (pair a b).Fits L := by
  simpa [-List.mem_append,-List.mem_cons,List.forall_mem_cons,and_assoc,
    Fits,Report.pair,List.forall_mem_append,Step.fits] using And.intro x y

theorem Fits.seq (x : a.Fits L) (y : b.Fits L) : (seq a b).Fits L := by
  simpa [-List.mem_append,-List.mem_cons,List.forall_mem_cons,and_assoc,
    Fits,Report.seq,List.forall_mem_append,Step.fits] using And.intro x y

theorem Fits.branch (x : q.Fits L) (y : b.Fits L) : (branch q b).Fits L := by
  simpa [-List.mem_append,-List.mem_cons,List.forall_mem_cons,and_assoc,
    Fits,Report.branch,List.forall_mem_append,Step.fits] using And.intro x y

theorem Fits.casesTag (x : a.Fits L) (y : b.Fits L) : (casesTag a b).Fits L := by
  simpa [-List.mem_append,-List.mem_cons,List.forall_mem_cons,and_assoc,
    Fits,Report.casesTag,List.forall_mem_append,Step.fits] using And.intro x y

theorem stop_fits (n : ℕ) (v : A) : (stop (K:=K) n v).Fits L := by
  simp [Fits,Report.stop,Step.fits]

theorem Fits.write (x : b.Fits L) (y : u.Fits L) (j n : ℕ) :
    (write j n b u).Fits L := by
  simpa [-List.mem_append,-List.mem_cons,List.forall_mem_cons,and_assoc,
    Fits,Report.write,List.forall_mem_append,Step.fits] using And.intro x y

theorem Fits.next (x : b.Fits L) (y : c.Fits L) (j n : ℕ) :
    (next j n b c).Fits L := by
  simpa [-List.mem_append,-List.mem_cons,List.forall_mem_cons,and_assoc,
    Fits,Report.next,List.forall_mem_append,Step.fits] using And.intro x y

theorem Fits.tab (x : h.Fits L) (y : u.Fits L) (v : I → B) : (tab h v u).Fits L := by
  simpa [-List.mem_append,-List.mem_cons,List.forall_mem_cons,and_assoc,
    Fits,Report.tab,List.forall_mem_append,Step.fits] using And.intro x y

theorem Fits.scan {W : Type} (x : h.Fits L) (y : b.Fits L) (t : c.Fits L)
    (s : Layout K W B) : (scan h s b c).Fits L := by
  simpa [-List.mem_append,-List.mem_cons,List.forall_mem_cons,and_assoc,
    Fits,Report.scan,List.forall_mem_append,Step.fits] using And.intro y (And.intro x t)
end Report
end FastLDMI.Audit.Matoya
