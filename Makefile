KEY_JAR=tools/key-cli-3.1.0-dev.jar
CI_TOOL=tools/key-citool-1.7.0-mini.jar

CHECKER=java -Dlogback.configurationFile=./gradle/disablelogging.xml -Dkey.contractOrder="contract-order.txt" -cp "$(KEY_JAR):$(CI_TOOL)" io.github.wadoon.keycitool.CheckerKt
checkCommand=$(CHECKER) --no-auto-mode --proof-path src/main/key
checkOverflowCommand=$(CHECKER) -v --no-auto-mode --proof-path src/main/key-overflow
DOUBLE_CHECKER=java -Dlogback.configurationFile=./gradle/disablelogging.xml -Dkey.contractOrder="contract-order-double.txt" -cp "$(KEY_JAR):$(CI_TOOL)" io.github.wadoon.keycitool.CheckerKt
checkDoubleCommand=$(DOUBLE_CHECKER) --no-auto-mode --proof-path src/main/key-double

# Translate a contracts file into repeated shell-quoted CLI arguments.
# Usage: $(call contract_args,<option>,<file>)
# Skips blank lines and lines starting with '#' (after optional whitespace).
define contract_args
$(shell awk -v flag='$(1)' 'function q(s) { gsub(/\047/, "\047\\\047\047", s); return "\047" s "\047" } { sub(/\r$$/, "") } /^[[:space:]]*#/ { next } /^[[:space:]]*$$/ { next } { if (n++) printf " "; printf "%s %s", flag, q($$0) }' '$(2)')
endef

default:
	@echo Available targets:
	@sed -n 's/^\([a-zA-Z_-]\+\):.*/   \1/p' Makefile

proofSettings:
	mkdir -p $${HOME}/.key
	cp proofIndependentSettings.props $${HOME}/.key
	touch $${HOME}/.key/proof-settings.props

overflow-run: proofSettings
	java -Dkey.contractOrder="contract-order.txt" -jar $(KEY_JAR) prove src/main/key-overflow/project.key

run: proofSettings
	java -Dkey.contractOrder="contract-order.txt" -jar $(KEY_JAR) prove src/main/key/project.key

double-run: proofSettings
	java -Dkey.contractOrder="contract-order-double.txt" -jar $(KEY_JAR) prove src/main/key-double/project.key

compile:
	./gradlew compileJava

test:
	./gradlew test

constr-src:
	rm -rf src/main/java-constr
	cp -r src/main/java src/main/java-constr
	sed -i 's/no_state int bucketStart/int bucketStart/' src/main/java-constr/de/wiesler/BucketPointers.java
	sed -i 's/no_state int bucketSize/int bucketSize/' src/main/java-constr/de/wiesler/BucketPointers.java

constr-overflow-src:
	rm -rf src/main/java-constr-overflow
	cp -r src/main/java src/main/java-constr-overflow
	sed -i 's/no_state int bucketStart/int bucketStart/' src/main/java-constr-overflow/de/wiesler/BucketPointers.java
	sed -i 's/no_state int bucketSize/int bucketSize/' src/main/java-constr-overflow/de/wiesler/BucketPointers.java

double-constr-src:
	rm -rf src/main/java-double-constr
	cp -r src/main/java-double src/main/java-double-constr
	sed -i 's/no_state int bucketStart/int bucketStart/' src/main/java-double-constr/de/wiesler/doubles/BucketPointers.java
	sed -i 's/no_state int bucketSize/int bucketSize/' src/main/java-double-constr/de/wiesler/doubles/BucketPointers.java

check: check-methods check-constructors check-overflow-methods check-overflow-constructors check-double

check-methods: proofSettings
	$(checkCommand) $(call contract_args,--forbid-contract,contracts/ignore.txt) $(call contract_args,--forbid-contract,contracts/constructors.txt) --statistics statistics-methods.json src/main/key/project.key

check-constructors: constr-src proofSettings
	$(checkCommand) $(call contract_args,--contract,contracts/constructors.txt) --statistics statistics-constructors.json src/main/key/project-constr.key

check-double: check-double-methods check-double-constructors

check-double-methods: proofSettings
	$(checkDoubleCommand) $(call contract_args,--forbid-contract,contracts/double/ignore.txt) $(call contract_args,--forbid-contract,contracts/double/constructors.txt) --statistics statistics-double-methods.json src/main/key-double/project.key

check-double-constructors: double-constr-src proofSettings
	$(checkDoubleCommand) $(call contract_args,--contract,contracts/double/constructors.txt) --statistics statistics-double-constructors.json src/main/key-double/project-constr.key

check-overflow-methods: proofSettings
	$(checkOverflowCommand) $(call contract_args,--contract,contracts/overflow.txt) $(call contract_args,--forbid-contract,contracts/constructors.txt) --statistics statistics-overflow-methods.json src/main/key-overflow/project.key

check-overflow-constructors: constr-overflow-src proofSettings
	$(checkOverflowCommand) $(call contract_args,--contract,contracts/constructors.txt) --statistics statistics-overflow-constructors.json src/main/key-overflow/project-constr.key
