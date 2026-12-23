"""Typeset the English proof guide on macOS using ReportLab."""
import os
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parents[4]
OUT = ROOT / 'output/pdf/Graham-475-five-lean.pdf'
OUT.parent.mkdir(exist_ok=True,parents=True)
FONTS = Path(os.getenv('FONT_DIRECTORY','/System/Library/Fonts/Supplemental'))
for k,f in [('Body','Georgia'),('Heavy','Georgia Bold'),('It','Georgia Italic'),
            ('Both','Georgia Bold Italic'),('Sans','Arial'),('Bold','Arial Bold'),
            ('Mono','Andale Mono')]:
    pdfmetrics.registerFont(TTFont(k,str(FONTS/(f+'.ttf'))))
pdfmetrics.registerFontFamily('Body',normal='Body',bold='Heavy',italic='It',boldItalic='Both')
pageW,H = A4
L=51.5
R=pageW-L
W=R-L
blue='#15314B'
ink='#192E3D'
teal='#116961'
soft='#E9F4F1'
gray='#485F70'
light='#C9D8DF'
pale='#F1F5F7'
white='#FFFFFF'
c=Canvas(str(OUT),pagesize=A4,pageCompression=1)
c.setTitle('Five omitted residues in prime cyclic groups | Erdős 475')
c.setAuthor('Adrián González Mesa (project direction) with OpenAI Codex')
c.setSubject('Proof guide and verification scope for the Lean 4.37.1 formalization')
c.setKeywords('Erdős 475, Graham orderings, Lean, partial sums')
c.setCreator('Lean proof guide')
def label(x,y,s,size=10,font='Sans',fill=ink,align='left',maxwidth=None):
    if maxwidth and pdfmetrics.stringWidth(s,font,size)>maxwidth:
        raise ValueError(f'Overflow at {s!r}')
    missing={ch for ch in s if ord(ch) not in pdfmetrics.getFont(font).face.charWidths}
    if missing:
        raise ValueError(f'Glyphs {font}: {missing}')
    c.setFont(font,size)
    c.setFillColor(HexColor(fill))
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,H-y,s)

def box(x,y,w,h,color):
    c.setFillColor(HexColor(color))
    c.rect(x,H-y-h,w,h,fill=1,stroke=0)

def line(y,x=L,end=R,color=light,width=.55):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x,H-y,end,H-y)

def para(s,y,fs=11.15,lead=16.1,gap=10,x=L,w=W,font='Body',fill=ink):
    style=ParagraphStyle('copy',fontName=font,textColor=HexColor(fill),fontSize=fs,
                         leading=lead,allowWidows=0,allowOrphans=0,splitLongWords=0)
    p=Paragraph(s,style)
    n,h=p.wrap(w,H)
    p.drawOn(c,x,H-y-h)
    return y+h+gap

def head(y,s):
    label(L,y+13,s,14.4,'Heavy',blue,maxwidth=W)
    return y+23

def begin(no,tag,title,size=24.2):
    label(L,35,'ERDŐS 475    /    ADDITIVE COMBINATORICS',8.55,'Bold',teal)
    label(R,35,'PARTIAL RESULT    /    RESEARCH NOTE',8.55,'Bold',gray,'right')
    line(45)
    label(L,72,f'{no:02d}    /    '+tag.upper(),9.0,'Bold',teal)
    label(L,105,title,size,'Heavy',blue,maxwidth=W)
    line(795)
    footer='23 Dec 2026  /  Adrián González Mesa  /  AI-assisted Lean formalization  /  '
    label(L,813,footer,8.5,'Sans',gray)
    link_x=L+pdfmetrics.stringWidth(footer,'Sans',8.5)
    label(link_x,813,'CC BY 4.0',8.5,'Bold',teal)
    c.linkURL('https://creativecommons.org/licenses/by/4.0/',(link_x,H-816,link_x+45,H-802),relative=0,thickness=0)
    label(R,813,f'Graham orderings      ·      {no} / 4',8.5,'Sans',gray,'right')
    c.bookmarkPage('page'+str(no))
    c.addOutlineEntry(title,'page'+str(no),level=0)
    return 125

def end(y):
    print(c.getPageNumber(),'end of content',round(y,1),'bottom limit 782')
    if y>782:
        print('REVIEW overrun',round(y-782,1))
    c.showPage()

def grid(y,widths,headers,rows,fs=10.4,rh=27):
    assert abs(sum(widths)-W)<.1
    for i,vals in enumerate([headers,*rows]):
        assert len(vals)==len(widths)
        box(L,y,W,rh,blue if i==0 else (pale if i%2 else white))
        x=L
        for j,(text,w) in enumerate(zip(vals,widths)):
            label(x+9,y+rh*.5+3.45,text,9.3 if i==0 else fs,'Bold' if i==0 or j==0 else 'Sans',
                  white if i==0 else teal if j==0 else ink,maxwidth=w-15)
            x+=w
        y+=rh
    line(y)
    return y+15

def code(y,rows):
    box(L,y,W,24+len(rows)*14,pale)
    for i,s in enumerate(rows):
        label(L+11,y+17+i*14,s,9.85,'Mono',blue,maxwidth=W-20)
    return y+30+len(rows)*14

def source(x,y,s,url):
    label(x,y,s,9.9,'Bold',teal)
    w=pdfmetrics.stringWidth(s,'Bold',9.9)
    line(y+2,x,x+w,teal,.35)
    c.linkURL(url,(x,H-y-4,x+w,H-y+12),relative=0,thickness=0)
    return x+w+20

y=begin(1,'The result','Five omitted residues in prime cyclic groups',21.2)
box(L,y,W,101,soft)
box(L,y,2.4,101,teal)
label(L+15,y+20,'THEOREM     /     Erdos475.omit_five',9.4,'Bold',teal)
top=para('Let <i>p</i> be prime. Remove five distinct elements from the nonzero residues modulo <i>p</i>. '
         'The remaining <i>p</i> − 6 residues can be ordered so that all nonempty partial sums are distinct. '
         'There is no restriction on the total sum.',y+30,12.1,17.4,0,L+15,W-31)
assert top<=y+98
y+=118
y=para('<b>From four to five.</b> Tormo Costa and Lyons cover four omissions. With five, an opposite pair still leaves at most three unpaired omissions. This proof also covers the case where all five are unpaired, as in the example below.',y)
y=head(y+4,'Why a final zero is allowed')
y=para('For <i>p</i> = 11, remove 2, 6, 7, 8 and 10. Follow the remaining steps 1, 3, 4, 5 and 9. '
       'The five filled points below give the partial sums reduced modulo 11.',y,gap=3)
xs=[L+22+i*(W-44)/5 for i in range(6)]
yy=y+32
for j,d in enumerate([1,3,4,5,9]):
    a,b=xs[j],xs[j+1]
    line(yy,a+12,b-13,'#819C9F',1.05)
    label((a+b)/2,yy-9,'+ '+str(d),9.2,'Bold',gray,'center')
for j,v in enumerate([0,1,4,8,2,0]):
    c.setFillColor(HexColor(teal if j else white))
    c.setStrokeColor(HexColor(teal if j else '#90A6B1'))
    c.setLineWidth(.9)
    c.circle(xs[j],H-yy,12,fill=1,stroke=1)
    label(xs[j],yy+4,str(v),11.5,'Bold',white if j else gray,'center')
    label(xs[j],yy+28,'excluded' if not j else 'sum '+str(j),8.65,'Sans',gray,'center')
y=yy+42
y=para('The starting zero is excluded. The zero reached after five steps is compared only with 1, 4, 8 and 2. Comparing it with the starting zero would invalidate every order of this set.',y)
y=head(y+5,'How the proof covers all primes')
y=grid(y+1,[121,221,W-342],['Prime range','Proof method','Evaluation'],[
    ('7 to 509','Finite coverage up to scaling','Lean kernel'),
    ('521 to 22,483','Elimination of possible failures','Compiled Lean'),
    ('From 22,490','Uniform lifting bound','Lean kernel')],10.4,26)
y=para('The middle range contains 2,418 primes. Lean proves that the single finite check on page 3 suffices. Evaluating it with <font name="Mono" size="10.15">native_decide</font> adds one explicit dependency on the compiler. Page 4 shows how to verify each part separately.',y,gap=12)
y=para('For small primes the proof counts scaled images of certified representatives. For large primes it finds a zero-sum lift whose positive entries add to at most (<i>p</i> − 7)/8. Two paths then produce the cycle.',y,10.8,15.2,12)
y=para('The equivalent natural-subtraction statement <font name="Mono" size="10.0">Erdos475.five_all</font> also covers the empty set at 2, 3 and 5. The addition convention in the theorem above excludes these trivial cases.',y,10.4,14.8,0,fill=gray)
end(y)

y=begin(2,'Construction','From five omissions to a simple cycle',22.8)
y=head(y,'First reduce to a zero sum')
y=para('At <i>p</i> = 7 one step remains. Assume <i>p</i> ≥ 11. If the five omissions have nonzero sum, rescale it to one. A missing residue <i>x</i> &gt; 1 has an available predecessor, since otherwise the omissions would be 1 through 5, with sum 15, which cannot equal 1 modulo <i>p</i>. Replace <i>x</i> by <i>x</i> − 1. The new missing set has sum zero.',y)
y=para('Rotate a solution of this zero-sum instance to start with <i>x</i>, then change its first step to <i>x</i> − 1. This translates every nonempty partial sum by the same amount. Undo the scaling. If the omitted set contains an opposite pair, at most three omissions are unpaired and the earlier result for at most four unpaired elements applies.',y)
y=head(y+4,'Three sufficient constructions')
y=para('Write <i>p</i> = 2<i>n</i> + 3. Choose any two omissions and let <i>P</i> be the negative of their sum. With no opposite pair, <i>P</i> is nonzero. Multiply all five entries by <i>q</i>/<i>P</i>, for <i>q</i> = 1, 2 or 3. We seek centered integer representatives of the following form, with ε = ±1.',y,gap=5)
label(pageW/2,y+16,'(x,  −x − q,   εs,   −ε(s + g),   q + εg)',14,'It',teal,'center')
y+=31
y=para('Set <i>h</i> = <i>n</i> − <i>s</i> − <i>g</i>. The five magnitudes and the auxiliary magnitude <i>g</i> must be positive, distinct and at most <i>n</i>. Require <i>x</i> outside {<i>q</i>, <i>g</i> − <i>q</i>, <i>g</i>} and either <i>x</i> &gt; <i>s</i> or <i>x</i> + <i>q</i> &lt; <i>s</i>. The table gives the remaining bounds. Both endpoints of each excluded interval are included.',y,gap=9)
y=grid(y,[31,133,88,92,W-344],['q','Minima for g, h, s − g','Exclude h − g','Exclude s − 2g','Also exclude x'],[
    ('1','12, 11, 13','[−9, 7]','[−7, 9]','g + 1, g + 2, s + g + 1'),
    ('2','9, 9, 9','[−13, 7]','[−15, 8]','n − 3, s + 2, s − 4'),
    ('3','7, 7, 7','[−8, 6]','[−8, 8]','2')],10.25,24.5)
y=head(y,'Why these inequalities suffice')
y=para('A two-block path and its reflected return give a simple cycle using every nonzero step except ±<i>q</i>. Three disjoint pairs of consecutive steps have the required signs. Replace each pair by its sum. These contractions restore −<i>q</i>, −ε<i>g</i> and <i>q</i>, leaving precisely the five omissions. Each contraction deletes an intermediate vertex, preserving simplicity.',y)
y=para('Lean verifies the finite lists of available adjacencies, then extends them to arbitrary lengths by parity and distance from endpoints. Five finite grids certify 1,051,100 inclusions. The theorem <font name="Mono" size="9.85">Graham.Pent.rules</font> has no remaining table hypothesis.',y,gap=5)
y=para('Source guide     General.lean   /   Fin5Gate.lean   /   PentApply.lean   /   PentRows.lean',y+6,9.45,12,0,font='Sans',fill=gray)
end(y)

y=begin(3,'Exhaustion','Eliminating a hypothetical failure',22.7)
y=para('For any chosen pair, at least one of the three scales makes the other three centered entries sum to <i>q</i> over the integers. If the first scale wraps around the modulus, the three have the same sign. Exactly two magnitudes above <i>p</i>/4 call for doubling, and three call for tripling. Boundary cases are kept in the proof.',y)
y=para('Failure at such a scale forces one of 2,922 short linear equations. Using the zero-sum relation, invertible factors and the exclusion of zero, repeated or opposite entries leaves 891 possible forms for the pair. Up to permutation these yield 176 types.',y)
y=head(y+4,'From equations to points')
def step(y,n,title,s):
    label(L,y+11,str(n).zfill(2),10.4,'Bold',teal)
    return para('<b>'+title+'</b>  '+s,y,10.95,15.65,10,L+27,W-27)

y=step(y,1,'Choose a least type.','At a fixed prime take the least type that vanishes on any counterexample. Permute its coordinates to put the first equation in canonical form. No smaller type can vanish on any permutation of a counterexample.')
y=step(y,2,'Take a second cut.','Choose a pair and enumerate its possible equations. After eliminating the fifth coordinate, complementary minors of the two equations form a skew matrix <i>W</i>. Check a nonzero minor at the relevant primes. Discard a plane forced into an inadmissible relation or a smaller type.')
y=step(y,3,'Take a third cut.','Choose a pair whose possible rows <i>f</i> have <i>Wf</i> nonzero over the integers. When a scale restriction is needed, a verified identity justifies it. A counterexample fails for every pair, so one exhaustive choice at each stage suffices.')
y=step(y,4,'Treat rank loss first.','If the prime divides every coordinate of <i>Wf</i>, the whole plane remains possible. Two checked columns <i>X</i> and <i>Y</i> give the projective representatives <i>X</i> and <i>tX</i> + <i>Y</i> with <i>t</i> ranging over the field. Otherwise divide by the common gcd to obtain an integer direction spanning the possible line.')
y=step(y,5,'Check the remaining primes.','On a regular line try another pair. If all relevant integer dot products are nonzero, only their prime divisors need checking. Otherwise the fallback tests all primes below the lifting bound. Each surviving point needs a construction, a short lift or a verified exceptional order.')
y=head(y+4,'The exact finite calculation')
y=para('Lean proves soundness for this Boolean test before the computation runs. The arguments specify the two exceptional classes, the forms, the types, a sieve limit, the starting index and the number of types. A zero or out-of-range divisor query fails.',y,gap=6)
y=code(y,['batch finalCases family types 3694084 0 176 = true'])
y=para('Source guide     PentLeast.lean   /   PentReject.lean   /   PentEngine.lean   /   PentSweep.lean',y+5,9.45,12,0,font='Sans',fill=gray)
end(y)

y=begin(4,'Verification','What the Lean proof depends on',23.3)
y=para('The kernel checks the reduction of the full statement to one closed equality. '
       'The code of the finite test is written in Lean. The only use of compiled evaluation is in '
       '<font name="Mono" size="10">PentSweep.lean</font>. Lean 4.37.1 reports one dependency in addition to the three usual base axioms.',y,gap=5)
y=code(y,['Graham.Pent.Meter.sweep._native.native_decide.ax_1_1'])
y=para('This dependency asserts that deciding the displayed equality on page 3 returns true. The full conclusion requires trust in compilation and execution. The kernel alone verifies the implication <font name="Mono" size="10">five_of_check</font> and the two outer ranges in <font name="Mono" size="10">five_outer</font>.',y)
y=head(y+4,'Checks designed to expose errors')
y=step(y,1,'Missing sets.','For 128 through 509 the kernel checks 23,062,930 ordinary and 16 exceptional representatives. Their scaled images are disjoint between representatives and cover 9,464,700,146 zero-sum sets. A separate proof covers primes up to 127.')
y=step(y,2,'Dropped planes.','An independent program inspected 1,193,678 projective points at rank losses. The two points missed by the three rules occur at 569 and 571. The kernel verified all 570 and 572 points of the respective families, using no exceptional lists.')
y=step(y,3,'Exceptional orders.','The two lists at primes 541 and 577 give 535 and 571 distinct nonempty sums. Removing either list makes the modular test fail for its class. The kernel also rejects malformed words, missing rows and invalid sieve lookups.')
y=head(y+4,'Reproduce the check offline')
y=para('From the repository root, use Python 3.11 or later with Lean 4.37.1 and its matching <font name="Mono" size="10">leanc</font>. '
       'Set LEAN to the compiler path and MATHLIB to the built checkout pinned in the accompanying README. The following stages can share a fresh local build directory.',y,gap=6)
y=code(y,['proof=research/475/omisiones/lean5',
          'python3 -B "$proof/verify.py" --kernel',
          'python3 -B "$proof/verify.py" --sweep --resume',
          'python3 -B "$proof/verify.py" --resume'])
y=para('The last stage checks both formulations against the expanded predicate in a new Lean process. To rebuild everything in one pass, invoke the verifier without options.',y,10.65,14.9,10)
line(y+2)
y=para('Prior work includes Josep Tormo Costa’s results for three and four omissions and Cameron Lyons’s paired construction. This supplement concerns five arbitrary omissions. It makes no claim of historical priority or external review.',y+12,9.95,14.0,12,fill=gray)
x=source(L,y+3,'Formal Conjectures · 475','https://github.com/google-deepmind/formal-conjectures/blob/2f313cb05af25fe66b01b2e665291b4dd89dd345/FormalConjectures/ErdosProblems/475.lean#L40-L43')
x=source(x,y+3,'Tormo Costa · dense sets','https://github.com/jotorcos/erdos-475-results/blob/35c92d46f03676a0cf794d3f8abd451bd35170e4/followup-hx29xm/README.md')
x=source(x,y+3,'Lyons · paired quartet','https://github.com/Cameron-Lyons/formal-math-lab/blob/1651633ef313674018085b99981d1bd808da56c7/erdos/475-graham-rearrangement/notes/paired-quartet.md')
assert x-20<R
end(y+5)
c.save()
