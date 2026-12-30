# Hilfssätze zur linearen Schranke

Diese Hilfssätze ergänzen [Linear.md](Linear.md). In diesem Text ist der Index $n$ stets die Anzahl der möglichen Züge nach dem ersten. Die Version mit festem Horizont in [FesterHorizont.md](FesterHorizont.md) ist davon unabhängig.

## 1. Reduktion und endliche Horizonte

Berrys Austauschgleichung samt Herleitung steht in [FesterHorizont §2](FesterHorizont.md). Sie ist auch für ungleiche Anfangsmittel gültig. Erhöhen der Erfolgsform oder Senken der Fehlerform des ersten Arms erhöht die Lücke, im schwachen Sinn. Die Formenordnung bleibt an allen gleich benannten Kindern erhalten. Die prädiktive Erfolgswahrscheinlichkeit steigt, und der Erfolg führt zu den günstigeren Formen. Damit folgt die Behauptung durch Induktion ab dem Blatt. Auf dem zweiten Arm gilt das gespiegelte Argument. Insbesondere wächst die Lücke mit dem ersten Mittel und fällt mit dem zweiten, jeweils bei festen Massen.

Es genügt deshalb ein gemeinsames Mittel $p$ zwischen den beiden Mitteln. Bei $s=t$ herrscht dann Symmetrie. Für $t-s>n$ liefert [der verschobene Horizont](../SHIFT.md) schon die strikte Aussage bei $n\ge1$. Der folgende direkte Beweis macht diesen Text unabhängig von den Lean-Beweisen.

Bezeichne die zentrierten Anzahlen der Erfolge auf den beiden Stapeln mit $X,Y$, ohne Teilung durch die Standardabweichung. Die Massen sind stets $S\le s+n<t\le T$. Bilde eine symmetrische Hilfsrekursion mit Blattwert $(X-Y)/t$ und an beiden Stapeln Erfolgswahrscheinlichkeit $q(Z)=\min(1,\max(0,p+Z/t))$ für den jeweiligen Stand $Z$. Der Schritt addiert einen Erfolg oder Misserfolg abzüglich $p$. Die Austauschgleichung ergibt antisymmetrische Werte $F_h(X,Y)$, wachsend in $X$, fallend in $Y$, jeweils im schwachen Sinn. Dies folgt direkt durch Induktion. Für $X,Y\ge0$ und zulässige Posterioren gilt $G_h\ge F_h$. Am Blatt folgt dies aus $X/S-Y/T\ge(X-Y)/t$. Bei der Rückwärtsinduktion stimmt die nötige Ordnung an Kindern mit nichtnegativen Ständen. Ist der neue erste Stand negativ, ist der positive Teil der Hilfsrekursion null. Ist der neue zweite Stand negativ, ist der negative Teil der echten Lücke null. Letzteres folgt aus der Mittelordnung und der Kindschranke bei zwei Nullständen und denselben Massen. Hier wird für alle nichtnegativen reellen Stände mit zulässigen Mitteln gleichzeitig induziert. Die beiden Erfolgswahrscheinlichkeiten sind $p+X/S\ge q(X)$ und $p+Y/T\le q(Y)$, also in der richtigen Richtung. Das beweist den Vergleich. Am Ursprung ist $F_n(0,0)=0$. Auf dem Weg mit ausschließlich Erfolgen am ersten Stapel ist der Blattvergleich strikt. Auf diesem Weg sind die Hilfswerte wegen $F_h(X,0)\ge0$ nichtnegativ. Der strikt bessere erste Erfolgszweig überträgt den strikten Vergleich daher durch jede Abschneidung bis zum Ursprung, da seine Wahrscheinlichkeit positiv ist.

**Endlich viele kleine Horizonte.** Für festes $n\ge1,\ p\in[\kappa,1-\kappa]$ und $0\le t-s\le n$ gilt gleichmäßig auf dem ganzen Baum
$$
          tG_h/\sigma(p)=d_h(X_i-Y_j)+O_{n,\kappa}(1/t)
$$
mit standardisierten Summen und $d_h$ aus [Leiter §1](Leiter.md). Am Blatt folgt dies aus der Mittelwertformel. Im Schritt genügen die beschränkten Argumente, die Lipschitzstetigkeit der positiven und negativen Teile und die um $O_{n,\kappa}(1/t)$ geänderten prädiktiven Wahrscheinlichkeiten. Weil $d_h$ ungerade ist und auf $z\ge0$ allein der Weg mit nur Erfolgen mindestens die Steigung $p^h$ liefert, hat der gerade gewählte Stapel an jedem aktiven Nachfolger einen Stand mindestens gleich dem anderen abzüglich $C_{n,\kappa}/t$. Auf einem Weg durch die ausgewählten Vorgänger fällt daher das Minimum beider Stände pro Schritt um höchstens $C_{n,\kappa}/t$. In der Ableitungsformel Linear (29), die unmittelbar aus FesterHorizont (2) durch Skalierung folgt, kosten alle negativen Beiträge zusammen höchstens $O_{n,\kappa}(1/t)$. Die inneren Faktoren $c_{ij}$ sind bereits durch die obige Näherung $O_{n,\kappa}(1/t)$. Am Blatt $(n,0)$ mit ausschließlich Erfolgen auf dem ersten Stapel beträgt der Endstand $n(1-p)/\sigma(p)$, alle Vorzeichen auf dieser Achse sind strikt positiv für großes $t$, die Wahrscheinlichkeit ist mindestens $\kappa^n$. Dieser Beitrag bleibt von null getrennt. Integration der Ableitung bis zur Symmetrie ergibt die strikte Aussage. Die Schwelle darf hier von $n$ und $\kappa$ abhängen, da es nur endlich viele solche Horizonte gibt.

## 2. Ausrollen der Differenz und Intervall der aktiven Punkte

An einem festgehaltenen Paar von Stapeln ergibt jede Reihenfolge dieselben Posterioren am selben Gitterpunkt. Für die Differenz zwischen dem exakten Wert $D$ und einem Test $A$ sei $\pi$ am Kind die Sekantensteigung des positiven Teils zwischen den beiden Werten. Bei Gleichheit nimmt man eins für einen positiven Wert und null sonst. Für den negativen Teil ist die Steigung $1-\pi$. Setze $w_{00}=1$ und $w_{ab}=\pi_{ab}w_{a-1,b}+(1-\pi_{ab})w_{a,b-1}$, mit null an fehlenden Vorgängern. Aus der Austauschgleichung folgt bei $N$ weiteren Aktualisierungen
$$
 D_{00}-A_{00}=\mathbb E\left[
 \sum_{a+b<N} w_{ab}(\mathcal T A'-A)_{ab}
      +\sum_{a+b=N} w_{ab}(D-A)_{ab}\right].
$$
Dazu setzt man die Kinddifferenzen rekursiv ein. Das Produkt der Wahrscheinlichkeiten steckt in der Erwartung über vollständige Stapel. Auf jeder Schicht liefern beide Eingänge zum selben Punkt die angegebenen komplementären Faktoren, da die Kinder nur von den bereits gelesenen Präfixen abhängen. Für die Ableitungsformel sind die analogen Faktoren in FesterHorizont (2) erklärt.

Es genügt, Linear (4) und (5) für binäre $\pi$ zu zeigen. Für feste Stapel ersetze dazu unabhängig an jedem Punkt $\pi$ durch eine Null oder Eins mit diesem Erwartungswert. Die neuen Gewichte haben bedingt auf die Stapel nach der Gewichtsrekursion die alten als Erwartungswerte, da das aktuelle Los unabhängig von den früheren ist. Für Linear (5) benutze noch die Dreiecksungleichung. Die folgenden notwendigen Ereignisse für die binären Gewichte hängen nur von den Stapeln ab, so dass auch die zusätzlich erzeugten Lose keine Unabhängigkeitsannahme über die Wege erfordern.

Für binäre $\pi$ nennen wir einen Punkt aktiv, wenn sein Gewicht eins ist. Auf jeder Schicht sind die aktiven $a$ ein zusammenhängendes Intervall oder die leere Menge. Denn aus einem Intervall $[l,r]$ ergibt die Rekursion im nächsten Schritt alle Punkte von $l+1$ bis $r$. Nur $l,r+1$ kommen zusätzlich in Frage. Das gilt auch bei $l=r$. Nach einer leeren Schicht folgen nur leere Schichten.

Der Weg der jeweils kleinsten aktiven $a$, solange er existiert, hat eine besondere Regel. Er macht im nächsten Schritt einen Zug auf dem zweiten Arm, falls der zugehörige Nachfolger den zweiten Arm auswählt, also dort $\pi=0$ ist. Andernfalls macht er einen Zug auf dem ersten Arm, sofern überhaupt ein Punkt aktiv bleibt. Denn der erste mögliche Nachfolger wäre genau der neue äußerste Punkt mit unverändertem $a$. Die entsprechende Regel für die größten $a$ ist gespiegelt.

Der linke Randweg ist nur die Folge der kleinsten aktiven $a$. Beim Erhöhen von $a$ kann der erreichte Punkt auch vom anderen aktiven Vorgänger her ausgewählt worden sein. Deshalb benutzen wir an diesem Randweg nur die gerade genannte Testregel für den zweiten Arm. Für die Vorwärtsrechnung wählen wir unabhängig davon einen Weg durch Rückverfolgung der in der Gewichtsrekursion tatsächlich ausgewählten Vorgänger des Endpunkts. Auf diesem Weg erfüllt nach einem Zug auf dem ersten Arm der erreichte Punkt $Z\ge-C_3\rho$, nach einem Zug auf dem zweiten $Z\leC_3\rho$. Am rechten Rand gilt die gespiegelte Unterscheidung.

Die Differenz in Linear (5) kann nur an den beiden zusätzlichen Kandidaten der nächsten Schicht von null verschieden sein. Beim linken Kandidaten ist der Vorgänger auf dem Weg der kleinsten $a$, beim rechten auf dem Weg der größten. Das gilt unabhängig davon, ob der Kandidat selbst aktiv wird.

**Vorwärts.** Auf einem Weg durch die tatsächlich gewählten Vorgänger zerlege man die Züge des ersten Arms in Blöcke. Ein Block beginnt beim Zähler $d$ mit $Z\le C_3\rho$ nach dem letzten Zug des zweiten Arms oder mit fest beschränktem $Z$ am Start. Nach jedem Zug $k$ des Blocks gilt $Z\ge-C_3\rho$. Die gegnerische Höhe bleibt innerhalb des Blocks fest. Linear (6) und die Schrittgrenze von $r_Ac$ geben mit den positiven Zusätzen in Linear (7)
$$
                      W^+_k\ge W^+_d-C_5\rho
$$
oder im allerersten Block ab dem Start dieselbe Aussage mit einer festen Schranke anstelle von $C_5\rho$. Damit kann jede Abnahme des laufenden Minimums in einem späteren Block höchstens $C_5\rho$ betragen.

**Rückwärts.** Betrachte jetzt einen linken Kandidaten $(a,b+1)$ mit $|Z_{a,b+1}|\le D_0$. Sein aktiver Vorgänger $(a,b)$ wird durch den Weg der kleinsten $a$ erreicht. Für einen Block von Zügen des ersten Arms auf diesem Weg bleibe der zweite Zähler bei $j$. Der erste Zähler wächst von $d$ bis $e$. An jeder Stelle $d\le k<e$ musste der sonst bevorzugte nächste Zug des zweiten Arms verworfen werden. Somit gilt am getesteten Punkt

$$
             U_k-V_{j+1}+r_A c(k,j+1)\ge-C_3\rho .
$$

Die verschobenen Argumente von $c$ zählen hier wie alle Indizes ab dem Vergleichsstart. Endet der Block mit einem anschließenden Zug auf dem zweiten Arm, gilt

$$
             U_e-V_{j+1}+r_A c(e,j+1)\le C_3\rho .
$$

Fehlt dieser anschließende Zug, ist $e=a,\ j=b$. Dann ist derselbe Ausdruck am linken Kandidaten durch $D_0$ beschränkt. Die Höhe $V_{j+1}$ ist für alle Tests dieses Blocks dieselbe. Das folgt daraus, dass wir die beiden Stapel im Voraus festhalten. Beim Vergleich von $c(k,j+1)$ mit $c(e,j+1)$ bleibt vor jedem Schritt $\nu$ in dieser Zeile genügend Zeit für die $a-\nu+1$ noch nötigen Züge des ersten Arms. Tatsächlich ist $a+b+1\le N$.

Subtraktion und Linear (6), (7) liefern $W^-_{a-k}\ge W^-_{a-e}-C_5\rho$ oder die entsprechende feste Schranke im ersten rückwärts gelesenen Block. Der Nenner für die Schrittgrenze auf der getesteten Zeile wird in Linear §3.1 nachgerechnet. Das gibt die zweite notwendige Richtung der Rekordbedingung. Am rechten Rand vertausche die Rollen.

## 3. Faltungsidentität

Für nichtnegative unabhängige Kopien von $H_-$ aus Leiter mit Summe $L_j$ nach $j$ Schritten und $L_0=0$ sei $B_0$ unabhängig mit Dichte $\Pr(H_->r)/\ell_-$ auf der positiven Halbachse. Für jede nichtnegative messbare Funktion $f$ gilt
$$
 \sum_{j\ge0}\mathbb E f(L_j+B_0)
    =\frac1{\ell_-}\mathbb E\sum_{j\ge0}
                 \int_{L_j}^{L_{j+1}} f(x)\,dx
    =\frac1{\ell_-}\int_0^\infty f(x)\,dx .
$$
Die erste Gleichheit folgt durch Einsetzen der Dichte. Die zweite folgt durch Aneinanderlegen der Intervalle, weil $L_j$ fast sicher gegen unendlich wächst. Nullschritte sind erlaubt. Das ist die in Linear (20) verwendete Faltung.

## 4. Positive Randwege

Für jeden festen Wert $C_0>0$ gibt es Zahlen $c,c'>0$ nur in Abhängigkeit vom kompakten Mittelbereich, so dass bei hinreichend kleinem $u=n/L$ und allen $n/3\le m\le 2n/3$ ein einzelner Stapel mit Anfangsmasse $s$ oder $t$ die Forderung
$$
 X_l\ge c+C_0 l\sqrt n/L \quad(1\le l\le m),
                   \qquad X_m\ge c\sqrt m
$$
mit Wahrscheinlichkeit mindestens $c'/\sqrt m$ erfüllt. Dabei ist $X_l$ wieder die standardisierte zentrierte Anzahl und $t-s\le n$. Die nötige Kleinheit von $u$ darf von $C_0$ abhängen.

Zunächst arbeite man unter unabhängigen Versuchen. Verlange einen Erfolg im ersten Schritt. Seine standardisierte Höhe nach Abzug von $C_0\sqrt n/L$ bleibt gleichmäßig positiv. Für die verbleibenden $k=m-1$ unabhängigen Schritte sei $Z_k$ die standardisierte Summe. Für $k\ge1$ gilt $\mathbb E Z_k^2=k,\ \mathbb E Z_k^4\le C k^2$, also $\mathbb E|Z_k|\ge c_1\sqrt k$ durch Interpolation. Da $\mathbb E Z_k=0$, hat der positive Teil den halben ersten Absolutmomentwert. Durch Cauchy-Schwarz gibt es daher feste $c_2,c_3>0$ mit $\Pr(Z_k\ge c_2\sqrt k)\ge c_3$.

Subtrahiere von jedem der $k$ Schritte $C_0\sqrt n/L$. Für die genannten guten Endwerte bleibt bei kleinem $u$ eine Summe $H\ge c_2\sqrt k/2$ aus Schritten mit Betrag höchstens $A$ übrig. Dann gibt es mindestens $c_4\sqrt k$ zyklische Anfangspositionen mit allen nichtleeren Teilsummen positiv. Dazu beginne bei einem Minimum der Summenkurve, so dass der Weg über eine Periode ab dort nichtnegativ ist. Bezeichne ihn mit $P_0=0,\ldots,P_k=H$. Für die Niveaus $0,2A,4A,\ldots$ strikt unter $H$ wähle jeweils den letzten Index $i<k$ mit $P_i$ höchstens gleich dem Niveau. Die Indizes sind verschieden, weil der nächste Schritt höchstens $A$ beträgt. Bis zum Ende der Periode sind alle späteren Höhen strikt größer als $P_i$, nach dem Umlauf sind sie mindestens $H>P_i$. Das beweist die Behauptung, auch bei periodischen Wörtern, denn gezählt werden Anfangspositionen. Die unabhängige Verteilung ist unter zyklischen Verschiebungen invariant. Zusammen mit dem ersten Erfolg liefert dies die benötigte Schranke und eine feste positive Reserve für alle Präfixe. Für $m=1$ genügt schon der erste Erfolg.

Die Beta-Mischung hat mindestens einen konstanten Teil der unabhängigen Wahrscheinlichkeit. In der Tat liefert die Rechnung zum Minimum des Wortquotienten in [Profil §6](Profil.md) auf allen Wörtern die untere Schranke $\exp(-C(m+1)/L)$ für das Verhältnis der Beta-Wahrscheinlichkeit zur unabhängigen Wahrscheinlichkeit. Dieser elementare Quotientenvergleich ist unabhängig von der linearen Schranke.

Die unabhängigen Rechenproben in [gitter.py](gitter.py) und [rand.py](rand.py) betreffen die Ableitung, die beiden Randregeln und die Mittelung. Für die asymptotischen Aussagen sind die obigen Abschätzungen erforderlich.
